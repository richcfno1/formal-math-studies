import Recurrence
import Horner
import Initial
import Dynamics
import Differences
import Seeds
import Bounds
import First
import Second
import Journal
import Crossing
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Phase

set_option pp.fullNames true
#print Sun.raw
#print Sun.R
#print Sun.ratio
#print Sun.F
#print Sun.U
#print Sun.D
#print Sun.E
#print Sun.gap
#print Sun.Poly.Cut
#check Sun.journal
#check Sun.sharp
#check Sun.strict_concavity
#check Sun.strict_log
#check Sun.df_bound
#check Sun.curvature
#check Sun.classification
#check Sun.gap_id

#print axioms Sun.expand
#print axioms Sun.c_next
#print axioms Sun.g_diff
#print axioms Sun.g_step
#print axioms Sun.difference
#print axioms Sun.coefficient
#print axioms Sun.recurrence
#print axioms Sun.Poly.val_add
#print axioms Sun.Poly.val_scale
#print axioms Sun.Poly.val_mul
#print axioms Sun.Poly.val_nn
#print axioms Sun.Poly.val_le
#print axioms Sun.Poly.val_lt
#print axioms Sun.R_pos
#print axioms Sun.Poly.step_ok
#print axioms Sun.Poly.row_ok
#print axioms Sun.zpos
#print axioms Sun.upos
#print axioms Sun.inverse
#print axioms Sun.normalized
#print axioms Sun.inverse_D
#print axioms Sun.inverse_E
#print axioms Sun.product_D
#print axioms Sun.product_E
#print axioms Sun.drift
#print axioms Sun.bend
#print axioms Sun.Poly.conc_ok
#print axioms Sun.Poly.seed_ok
#print axioms Sun.Poly.conc_base
#print axioms Sun.Poly.start
#print axioms Sun.Box.mul
#print axioms Sun.Box.add
#print axioms Sun.Box.weaken
#print axioms Sun.y_box
#print axioms Sun.b_box
#print axioms Sun.cube_box
#print axioms Sun.JL
#print axioms Sun.forces
#print axioms Sun.gains
#print axioms Sun.u_bound
#print axioms Sun.v_bound
#print axioms Sun.w_bound
#print axioms Sun.dv_bound
#print axioms Sun.df_step
#print axioms Sun.du_bound
#print axioms Sun.df_bound
#print axioms Sun.jump
#print axioms Sun.ev_bound
#print axioms Sun.ef_step
#print axioms Sun.eu_bound
#print axioms Sun.curvature
#print axioms Sun.strict_concavity
#print axioms Sun.strict_log
#print axioms Sun.gap_id
#print axioms Sun.raw_eq
#print axioms Sun.journal
#print axioms Sun.sharp
#print axioms Sun.Poly.val_cont
#print axioms Sun.Poly.val_mono
#print axioms Sun.Poly.low
#print axioms Sun.Poly.low_strict
#print axioms Sun.Poly.single_cross
#print axioms Sun.Poly.root
#print axioms Sun.cut1
#print axioms Sun.cut2
#print axioms Sun.cut3
#print axioms Sun.classification

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Recurrence", "Horner", "Initial", "Dynamics", "Differences", "Seeds", "Bounds", "First", "Second", "Journal", "Crossing", "Phase"]
  let env ← getEnv
  let mut visited := 0
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if mod.toString ∈ mods then
      visited := visited+1
      let names := env.header.moduleData[idx]!.constNames
      let mut thms := 0
      let mut priv := 0
      let mut axioms : NameSet := {}
      for n in names do
        let some c := env.find? n | throwError "missing declaration {n}"
        if c.isTheorem then
          thms := thms + 1
          if isPrivateName n then priv := priv + 1
        for ax in (← collectAxioms n) do
          unless ax == ``Classical.choice || ax == ``propext || ax == ``Quot.sound do
            throwError "unexpected dependency {ax} in {n}"
          axioms := axioms.insert ax
      IO.println s!"CHECK {mod} {names.size} {thms} {priv} {axioms.toList}"
  unless visited == mods.length do throwError "did not visit every module"
