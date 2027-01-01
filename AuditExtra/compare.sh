#!/usr/bin/env bash
# compare.sh [OPTIONS]: compare the theorems with the statements that stand apart from the proofs, with the program `lake comparator` of the Lean toolchain.
#   bash AuditExtra/compare.sh                                          the kernel of Lean, in a sandbox (Linux, needs bwrap)
#   bash AuditExtra/compare.sh --paranoid --inadvisably-no-sandbox      all checkers of the toolchain, without the sandbox
# Run it after `lake build MarkedFacets AuditExtra`, from any folder. OPTIONS go to `lake comparator`.
# Run 1: the 14 statements of MarkedFacets/Challenge.lean and 18 statements of AuditExtra/Challenge.lean, against AuditExtra/Solution.lean and the files that it imports.
# Run 2: Theorem K, against AuditExtra/SolutionK.lean, which cannot be imported together with the others.
# For each run: a file that states the theorems again, from the two Challenge files only and with `sorry` in the place of the proof; its export; the export of the proofs; the comparison.
# The program accepts if each theorem has exactly the stated type, uses only the three standard axioms, and passes the kernel again from the export.
set -euo pipefail
cd "$(dirname "$0")/.."
KERNEL="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
BIN="$(dirname "$(lake env which lean)")"
run() { # run NAME SOLUTION_MODULE, with the lines `THEOREM : STATEMENT` on standard input
  local d=.lake/compare-$1 module=$2 list names path; shift 2; mkdir -p "$d"; list=$(cat)
  { echo "import AuditExtra.Challenge"; printf '%s\n' "$list" | sed 's/^/theorem /; s/$/ := sorry/'; } > "$d/VerifyChallenge.lean"
  names=$(printf '%s\n' "$list" | sed 's/ :.*//')
  { printf '{"challenge_module": "VerifyChallenge", "solution_module": "%s",\n "theorem_names": [' "$module"
    printf '%s\n' "$names" | sed 's/.*/"&"/' | paste -sd, | tr -d '\n'
    printf '],\n "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}\n'; } > "$d/comparator.json"
  lake env lean -o "$d/VerifyChallenge.olean" "$d/VerifyChallenge.lean" > "$d/challenge.log" 2>&1 || { cat "$d/challenge.log"; exit 1; }
  path="$(lake env printenv LEAN_PATH):$PWD/$d"
  # shellcheck disable=SC2086
  LEAN_PATH="$path" "$BIN/leanexport" VerifyChallenge -- $KERNEL $names > "$d/VerifyChallenge.ndjson"
  # shellcheck disable=SC2086
  LEAN_PATH="$path" "$BIN/leanexport" "$module" -- $KERNEL $names > "$d/Solution.ndjson"
  echo "$module: $(printf '%s\n' "$names" | wc -l) theorems"
  lake comparator --config "$d/comparator.json" --challenge-from-export "$d/VerifyChallenge.ndjson" --solution-from-export "$d/Solution.ndjson" "$@"
}
{ for x in Theorem_A Theorem_B Corollary_1_1 Theorem_C Corollary_1_2 Corollary_1_3 Corollary_1_4 Theorem_D Theorem_E Theorem_F Theorem_G_a Theorem_G_b Theorem_H FrameMapsExist; do
    echo "MarkedFacets.Solution.$(printf '%s' "${x:0:1}" | tr 'TCF' 'tcf')${x:1} : MarkedFacets.Challenge.$x"; done
  for x in A B 1_1 C 1_2 1_3 1_4 D E F G_a G_b H I J 1_6 1_6_spans 1_7; do echo "AuditExtra.Solution.theorem_$x : AuditExtra.Challenge.Theorem_$x"; done; } | run main AuditExtra.Solution "$@"
echo "AuditExtra.SolutionK.theorem_K : AuditExtra.Challenge.Theorem_K" | run K AuditExtra.SolutionK "$@"
echo "COMPARE PASS"
