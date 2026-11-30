#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
lake build
lake env lean --stdin <<'LEAN'
import Proof

example : ¬ (type_of% @OMA.S_arxiv_1807_11899.main) := OMA.disproof
#print axioms OMA.disproof
#print axioms PeriodDoubling.parity_unrecognizable

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``OMA.disproof, ``PeriodDoubling.parity_unrecognizable] do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter (fun name => !allowed.contains name)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {decl}: {unexpected}"
LEAN
