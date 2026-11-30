#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
lake build
lake env lean --stdin <<'LEAN'
import Proof

example : ¬ (type_of% @OMA.S_mo_508309.main) := OMA.disproof
#print axioms OMA.disproof

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms ``OMA.disproof
  let unexpected := axioms.filter (fun name => !allowed.contains name)
  unless unexpected.isEmpty do
    throwError "Unaudited axioms in OMA.disproof: {unexpected}"
LEAN
