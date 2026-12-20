import Journal
import Branch
import Template
import Prune
import Criterion
import Family
import Local
import Tree
import Character
import Leaves
import Forcing
import Components
import Lower
import Upper
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer
#print Certified.dominates
#print Certified.twoOut
#print Certified.certified
#print Certified.pairing
#print Certified.dd2
#print Certified.minimalDD
#print Certified.decomposition
#print Certified.gamma
#print Certified.gammaCer
#print Certified.leaf
#print Certified.middle
#print Certified.twig
#print Certified.star
#print Certified.oneCentre
#print Certified.endBundle
#print Certified.twoCentres
#print Certified.good
#print Certified.conjecture
#print Certified.allReadings
#print Certified.crosses
#print Certified.hasTip
#print Certified.template
#print Certified.opposite
#print Certified.up
#print Certified.child
#print Certified.family
#print Certified.red
#print Certified.marks
#print Certified.retained
#print Certified.forest
#print Certified.enumerate
#print Certified.bit
#print Certified.atHub
#print Certified.hubset
#print Certified.selected
#print Certified.canonical
#print Certified.localRule
#print Certified.branch
#print Certified.supportRule
#check Certified.template_shape
#check Certified.template_unique
#check Certified.template_opt
#check Certified.necessary
#check Certified.preserving_criterion
#check Certified.corrected
#check Certified.tree
#check Certified.unique_decomposition
#check Certified.components
#check Certified.forest_value
#check Certified.dom_exact
#check Certified.cert_exact
#check Certified.any_decomposition
#check Certified.exact_gap
#check Certified.refuted
#check Certified.arbitrary_gap
#print axioms Certified.dom_possible
#print axioms Certified.cert_possible
#print axioms Certified.dom_opt
#print axioms Certified.cert_opt
#print axioms Certified.dom_le
#print axioms Certified.cert_le
#print axioms Certified.gamma_le
#print axioms Certified.pairing_cert
#print axioms Certified.leaf_support
#print axioms Certified.leaf_out
#print axioms Certified.two_force
#print axioms Certified.template_shape
#print axioms Certified.template_opt
#print axioms Certified.leaf_lifts
#print axioms Certified.template_unique
#print axioms Certified.template_min
#print axioms Certified.optimum_pair
#print axioms Certified.cut_pair
#print axioms Certified.minimal_pair
#print axioms Certified.slim
#print axioms Certified.unique_two
#print axioms Certified.local_swap
#print axioms Certified.no_fork
#print axioms Certified.domination_mono
#print axioms Certified.preserving_criterion
#print axioms Certified.necessary
#print axioms Certified.marked
#print axioms Certified.order
#print axioms Certified.sum_node
#print axioms Certified.size_split
#print axioms Certified.tree
#print axioms Certified.subforest
#print axioms Certified.spanning
#print axioms Certified.atQ
#print axioms Certified.atU
#print axioms Certified.atV
#print axioms Certified.atP
#print axioms Certified.atA
#print axioms Certified.atB
#print axioms Certified.red_pair
#print axioms Certified.forced
#print axioms Certified.unique_decomposition
#print axioms Certified.every_tip
#print axioms Certified.components
#print axioms Certified.forest_value
#print axioms Certified.a_leaf
#print axioms Certified.short_both
#print axioms Certified.long_pair
#print axioms Certified.count_lower
#print axioms Certified.no_hub
#print axioms Certified.dom_lower
#print axioms Certified.cert_lower
#print axioms Certified.hubset_mem
#print axioms Certified.hub_dom
#print axioms Certified.hub_cert
#print axioms Certified.dom_exact
#print axioms Certified.mark_cert
#print axioms Certified.cert_exact
#print axioms Certified.in_canonical
#print axioms Certified.from_local
#print axioms Certified.mid_not_leaf
#print axioms Certified.leaf_local
#print axioms Certified.mid_local
#print axioms Certified.twig_local
#print axioms Certified.no_tip
#print axioms Certified.end_local
#print axioms Certified.bundle_local
#print axioms Certified.propagate
#print axioms Certified.star_local
#print axioms Certified.branch_step
#print axioms Certified.single_local
#print axioms Certified.double_local
#print axioms Certified.good_template
#print axioms Certified.corrected
#print axioms Certified.ruled
#print axioms Certified.any_decomposition
#print axioms Certified.exact_gap
#print axioms Certified.refuted
#print axioms Certified.arbitrary_gap

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Journal", "Branch", "Template", "Prune", "Criterion", "Family", "Local", "Tree", "Character", "Leaves", "Forcing", "Components", "Lower", "Upper", "Answer"]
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
