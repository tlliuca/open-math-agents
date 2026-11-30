#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
lake build
lake env lean --stdin <<'LEAN'
import PrimeTiming

example : type_of% @OMA.S_oeis_a101513.main := OMA.solution
#print axioms OMA.solution
#print axioms Quet.prime_after_double

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``OMA.solution, ``Quet.all_invariants, ``Quet.appears_by, ``Quet.prime_after_double] do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter (fun name => !allowed.contains name)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {decl}: {unexpected}"
LEAN
