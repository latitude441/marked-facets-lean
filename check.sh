#!/usr/bin/env bash
# check.sh: the checks of VERIFY.md. It stops at the first failure.
#   bash check.sh            all four steps
#   bash check.sh files      file hashes and the form of the files; needs no Lean
#   bash check.sh build      lake build
#   bash check.sh axioms     the axioms of 60 theorems and definitions, among them all that the three tables of README.md name
#   bash check.sh compare    lake comparator: Challenge.lean against Solution.lean
# The script cannot show that a statement says what the paper says. Read Challenge.lean for that.
# Needs: Linux, bash, git, elan, and for `compare` also bwrap (package bubblewrap). Run `lake exe cache get` before the first build.
# LEAN_NUM_THREADS=4 in front of the command limits the number of threads and so the memory. The logs are in .lake/.
set -euo pipefail
cd "$(dirname "$0")"
fail() { echo "FAIL: $*"; exit 1; }

files() {
  echo "step files: hashes of VERIFY.md, form of the files"
  local n=0 want path have f names k
  # One line of VERIFY.md is `sha256  file` or `sha256  folder/`. The hash of a folder is the sha256 of the sorted list of the hashes of its files.
  while read -r want path; do
    case $path in
      */) [ -d "$path" ] || fail "$path is missing"
          have=$(find "${path%/}" -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum) ;;
      *)  [ -f "$path" ] || fail "$path is missing"; have=$(sha256sum < "$path") ;;
    esac
    [ "${have%% *}" = "$want" ] || fail "the hash of $path is not the one in VERIFY.md"
    n=$((n + 1))
  done < <(grep -E '^[0-9a-f]{64}  ' VERIFY.md)
  [ "$n" -gt 0 ] || fail "VERIFY.md has no hashes"
  for f in $(ls -A); do
    case $f in .git|.lake|VERIFY.md) continue ;; esac
    [ ! -d "$f" ] || f=$f/
    grep -qE "^[0-9a-f]{64}  $f\$" VERIFY.md || fail "$f is not in the list of VERIFY.md"
  done
  echo "  $n hashes agree"
  n=0
  while IFS= read -r -d '' f; do
    n=$((n + 1))
    [ "$(wc -l < "$f")" -le 10000 ] || fail "$f has more than 10000 lines"
    grep -qx 'module' "$f" || fail "$f is not a module"
    [ "$f" = ./Challenge.lean ] || ! grep -qE '(^|[[:space:]])sorry[[:space:]]*$' "$f" || fail "sorry in $f"
  done < <(find . -path ./.lake -prune -o -name '*.lean' -print0)
  echo "  $n Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean"
  names=$(sed -n '/"theorem_names"/,/]/p' comparator.json | grep -oE '"[^"]+"' | tr -d '"' | grep -vx theorem_names)
  for k in $names; do grep -qE "^theorem ${k##*.}( |\$)" Challenge.lean || fail "$k is not in Challenge.lean"; done
  k=$(printf '%s\n' "$names" | wc -l)
  [ "$(grep -cE '(^ *|:= )sorry$' Challenge.lean)" -eq "$k" ] || fail "Challenge.lean has a sorry that comparator.json does not name"
  [ "$(sed -n '/"permitted_axioms"/,/]/p' comparator.json | grep -oE '"[^"]+"' | tr -d '"' | grep -vx permitted_axioms | LC_ALL=C sort | tr '\n' ' ')" = "Classical.choice Quot.sound propext " ] ||
    fail "comparator.json permits other axioms"
  echo "  comparator.json: $k theorems, three permitted axioms"
}

mathlib() { [ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ] || fail "there is no compiled Mathlib; run: lake exe cache get"; }

build() {
  echo "step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)"
  mathlib
  { lake build && lake build Challenge Solution; } > .lake/check-build.log 2>&1 || { grep -E '^error|✖' .lake/check-build.log | head -20; fail "build"; }
  ! grep -E 'declaration uses .sorry' .lake/check-build.log | grep -vE '(^|[ /])Challenge\.lean:' || fail "a proof uses sorry"
  grep 'Build completed' .lake/check-build.log | sed 's/^/  /'
}

axioms_of() { # axioms_of FILE "MODULES" "NAMES"
  local out bad n
  { printf 'import %s\n' $2; printf '#print axioms %s\n' $3; } > ".lake/$1.lean"
  lake env lean ".lake/$1.lean" > ".lake/$1.log" 2>&1 || { grep -i error ".lake/$1.log" | head; fail "Lean could not print the axioms (.lake/$1.log)"; }
  out=$(tr '\n' ' ' < ".lake/$1.log" | sed "s/'[^' ]*' d/\n&/g")
  n=$(printf '%s\n' "$out" | grep -cE "depends on axioms: \[|does not depend on any axioms" || true)
  [ "$n" -eq "$(printf '%s\n' $3 | wc -l)" ] || fail "$n names have an axiom line, not $(printf '%s\n' $3 | wc -l) (.lake/$1.log)"
  bad=$(printf '%s\n' "$out" | sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p' | tr ',' '\n' | tr -d ' ' | grep . | grep -vxE 'propext|Classical\.choice|Quot\.sound' | sort -u || true)
  [ -z "$bad" ] || fail "other axioms: $bad"
  echo "  $n names, only the axioms propext, Classical.choice, Quot.sound"
}

axioms() {
  echo "step axioms"
  mathlib
  axioms_of check-axioms-1 "
    Solution MarkedFacets.ConnectedShapes Library.LiftLemma.Statement MarkedFacets.ShortPaper.OneUnknown MarkedFacets.ShortPaper.Pyramids MarkedFacets.ShortPaper.PrintedList
    MarkedFacets.ShortPaper.Lock MarkedFacets.ShortPaper.IntegerPoints MarkedFacets.ShortPaper.PathFormula
    Library.PrintedRing.Example Library.PrintedRing.Laurent" "
    RealizationSpaces.theorem_1 PT4.Topo.basic_is_space RealizationSpaces.theorem_2 RealizationSpaces.corollary_3
    MarkedFacets.Remarks.three_shapes_connected MarkedFacets.Remarks.polygon_shapes_connected MarkedFacets.Remarks.one_shape
    MarkedFacets.Remarks.shapes_connected LiftStatement.lift LiftStatement.three
    MarkedFacets.ShortPaper.example_half MarkedFacets.fields_and_topology_automatic MarkedFacets.facet_forms MarkedFacets.slack1
    MarkedFacets.flag_step MarkedFacets.slack2 MarkedFacets.ShortPaper.lemma_pyramids MarkedFacets.st_basic PT4.Ari.basic_sys MarkedFacets.st_points
    MarkedFacets.st_polar MarkedFacets.st_rank MarkedFacets.st_lattice MarkedFacets.st_lattice_same PT4.Gf.lay PT4.Gf.lay_ok PT4.Arith.cap0
    MarkedFacets.ShortPaper.printed_list MarkedFacets.ShortPaper.arsign_printed MarkedFacets.ShortPaper.code_range PT4.Arith.sep0 PT4.Arith.non_out
    PT4.Arith.hol_out PT4.Arith.c0_signs PT4.Arith.disj MarkedFacets.ShortPaper.basefacts_printed MarkedFacets.ShortPaper.printed_ok
    RealizationShort.lock RealizationShort.lemma_lock MarkedFacets.ShortPaper.integers_arith_printed MarkedFacets.ShortPaper.planes_core
    MarkedFacets.ShortPaper.readoff_printed MarkedFacets.ShortPaper.real_formula MarkedFacets.ShortPaper.path_formula
    MarkedFacets.ShortPaper.forest_formula MarkedFacets.ShortPaper.forest_ring MarkedFacets.st_frameok PL4F.bOnly
    PT4.PrintedJ.example_printed PT4.SlackRing.laurent PT4.SlackRing.ker_eq PT4.SlackRing.ker_inj"
  # A second file, because these modules cannot be imported together with the others.
  axioms_of check-axioms-2 "
    MarkedFacets.ShortPaper.RingPrintedSizes.TheoremJ" "
    PT4.PrintedJ.numbers PT4.PrintedJ.r1 PT4.PrintedJ.r2 PT4.PrintedJ.printed_ring PT4.PrintedJ.theorem_J_four"
  # A third file: the theorems of the longer text that are new in marked-facets-v2.8.
  axioms_of check-axioms-3 "
    MarkedFacets.IndependentSpans AuditExtra.Solution" "
    MarkedFacets.Marked.FacesEveryDimension.spans_independent MarkedFacets.Marked.FacesEveryDimension.independent_faces_spans
    AuditExtra.Solution.theorem_1_6_spans"
}

compare() {
  echo "step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)"
  mathlib
  lake comparator --config comparator.json > .lake/check-compare.log 2>&1 || { grep -E '^error|✖' .lake/check-compare.log | head -20; fail "compare"; }
  grep -q '^Your solution is okay!' .lake/check-compare.log || fail "compare: no verdict in the log"
  grep -E 'accepts the solution|^Your solution is okay!' .lake/check-compare.log | sed 's/^/  /'
}

case ${1:-all} in
  all) files; build; axioms; compare ;;
  files|build|axioms|compare) "$1" ;;
  *) sed -n '2,/^set /p' "$0" | grep '^#'; exit 2 ;;
esac
echo "CHECK PASS: ${1:-all}"
