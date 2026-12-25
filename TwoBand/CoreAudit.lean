import TwoBand.CoreAll
import Lean

/-!
# Kernel Axiom Audit for `TwoBand` Shared Spectral Height Core (209 modules)
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut found : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`TwoBand).isPrefixOf m do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for c in data.constants do
      if c.isUnsafe then continue
      decls := decls + 1
      if c.isTheorem then thms := thms + 1
      for ax in ← collectAxioms c.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {m}, declaration {c.name}"
        found := found.insert ax
  logInfo m!"Audited {modules} TwoBand core modules, {decls} safe declarations, {thms} theorems"
  logInfo m!"Axioms: {found.toList}"

#print axioms TwoBand.Core.two_band_spectral_height_ineq_lim
#print axioms TwoBand.Quadratic.quadratic_spectral_height_bound
#print axioms TwoBand.Quadratic.quadratic_spectral_height_bound_three
