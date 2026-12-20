import Partitions
import Cube
import Parity
import Alternating
import Table
import Second
import Witness
import Orders
import Exclude
import Nine
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Keith
#print Profile.Parts
#print Profile.top
#print Profile.Valid
#print Profile.mass
#print Profile.parts
#print Profile.P
#print Profile.H
#print Profile.E
#print Profile.Q
#print Profile.ExactOrder
#print Profile.F
#print Profile.G
#print Profile.D
#print Profile.chain
#print Profile.ConjectureOne
#print Profile.ConjectureTwo
#print Profile.readAt
#print Profile.test
#print Profile.index
#print Profile.row
#check Profile.mem_parts
#check Profile.step
#check Profile.read_step
#check Profile.step_table
#check Profile.signals
#check Profile.shifts
#check Profile.read_rows
#check Profile.test_zero
#check Profile.test2_zero
#check Profile.exclude
#check Profile.simple
#check Profile.changes_nine
#check Profile.block
#check Profile.cycle
#check Profile.nine_exact
#check Profile.corrected
#check Profile.cube_H1
#check Profile.cube_H2
#check Profile.F_ne
#check Profile.G_ne
#check Profile.first_order
#check Profile.zero_class
#check Profile.lifted_value
#check Profile.printed_zero
#check Profile.printed_one
#check Profile.conjecture_one
#check Profile.conjecture_two
#check Profile.first_failure
#check Profile.corrected_two
#check Profile.parity_period
#check Profile.both_orders
#print axioms Profile.mem_parts
#print axioms Profile.parts_mono
#print axioms Profile.split_parts
#print axioms Profile.attach_eval
#print axioms Profile.update
#print axioms Profile.step
#print axioms Profile.first
#print axioms Profile.start
#print axioms Profile.one
#print axioms Profile.two
#print axioms Profile.read_add
#print axioms Profile.read_zero
#print axioms Profile.read_sub
#print axioms Profile.read_mono
#print axioms Profile.read_one
#print axioms Profile.read_shift
#print axioms Profile.read_period
#print axioms Profile.twice
#print axioms Profile.test_zero
#print axioms Profile.test2_zero
#print axioms Profile.read_step
#print axioms Profile.step_table
#print axioms Profile.index_lt
#print axioms Profile.index_add
#print axioms Profile.index_mod
#print axioms Profile.row_reduce
#print axioms Profile.row_direct
#print axioms Profile.row_step
#print axioms Profile.signals
#print axioms Profile.shifts
#print axioms Profile.bit_reduce
#print axioms Profile.bit_direct
#print axioms Profile.signal_exists
#print axioms Profile.change_exists
#print axioms Profile.small_rows
#print axioms Profile.read_h
#print axioms Profile.read_first
#print axioms Profile.read_three
#print axioms Profile.read_rows
#print axioms Profile.test_read
#print axioms Profile.exclude
#print axioms Profile.simple
#print axioms Profile.changes_nine
#print axioms Profile.Q_zero
#print axioms Profile.Q_eq
#print axioms Profile.u3
#print axioms Profile.u9
#print axioms Profile.H_block
#print axioms Profile.U_step
#print axioms Profile.block
#print axioms Profile.cycle_step
#print axioms Profile.cycle
#print axioms Profile.nine
#print axioms Profile.nine_exact
#print axioms Profile.corrected
#print axioms Profile.second_clause_false
#print axioms Profile.E_eq
#print axioms Profile.E_zero
#print axioms Profile.e_eq
#print axioms Profile.e2
#print axioms Profile.d_eq
#print axioms Profile.d2
#print axioms Profile.de
#print axioms Profile.q_cube
#print axioms Profile.cube_H
#print axioms Profile.cube_H0
#print axioms Profile.cube_H1
#print axioms Profile.cube_H2
#print axioms Profile.A_step
#print axioms Profile.B_next
#print axioms Profile.F_next
#print axioms Profile.G_next
#print axioms Profile.D_next
#print axioms Profile.B_sign
#print axioms Profile.posF_next
#print axioms Profile.posG_next
#print axioms Profile.posF_bounds
#print axioms Profile.posF_increasing
#print axioms Profile.posG_bounds
#print axioms Profile.B_ne
#print axioms Profile.F_ne
#print axioms Profile.G_ne
#print axioms Profile.first_order
#print axioms Profile.zero_class
#print axioms Profile.field_one
#print axioms Profile.field_two
#print axioms Profile.product_lift
#print axioms Profile.lifted_H2
#print axioms Profile.lifted_value
#print axioms Profile.E_degree
#print axioms Profile.E_ne
#print axioms Profile.extract
#print axioms Profile.class0
#print axioms Profile.exact0
#print axioms Profile.exact1
#print axioms Profile.exact2
#print axioms Profile.three_exact
#print axioms Profile.printed_zero
#print axioms Profile.printed_one
#print axioms Profile.conjecture_one
#print axioms Profile.conjecture_two
#print axioms Profile.first_failure
#print axioms Profile.Q_order
#print axioms Profile.corrected_two
#print axioms Profile.parity_period
#print axioms Profile.both_orders

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Partitions", "Cube", "Parity", "Alternating", "Table", "Second", "Witness", "Orders", "Exclude", "Nine", "Keith"]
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
