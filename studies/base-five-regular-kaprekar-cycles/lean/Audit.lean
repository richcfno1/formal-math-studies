import Digits
import Borrow
import States
import Regions
import Permutation
import Partitions
import Doubling
import Return
import Stabilizer
import Short
import Slices
import Loops
import Descent
import Classification
import Members
import Kay
import Fixed
import Counting
import Codes
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Enumeration
#print Kaprekar.digits
#print Kaprekar.val
#print Kaprekar.histogram
#print Kaprekar.idx
#print Kaprekar.Index.down
#print Kaprekar.Index.size
#print Kaprekar.Index.delta
#print Kaprekar.Index.regular
#print Kaprekar.Index.primitive
#print Kaprekar.T
#print Kaprekar.Triple
#print Kaprekar.mass
#print Kaprekar.packed
#print Kaprekar.Good
#print Kaprekar.move
#print Kaprekar.branch
#print Kaprekar.parts
#print Kaprekar.residues
#print Kaprekar.Same
#print Kaprekar.returns
#print Kaprekar.sign
#print Kaprekar.sigma
#print Kaprekar.content
#print Kaprekar.F
#print Kaprekar.reduce
#print Kaprekar.Loop
#print Kaprekar.Reg
#print Kaprekar.Member
#print Kaprekar.PrimitiveMember
#print Kaprekar.conditions
#print Kaprekar.Admissible
#print Kaprekar.Conjecture
#print Kaprekar.Members
#print Kaprekar.Primitives
#check Kaprekar.digits_val
#check Kaprekar.val_digits
#check Kaprekar.down_counts
#check Kaprekar.T_bound
#check Kaprekar.strip_sub
#check Kaprekar.transition
#check Kaprekar.Good.three
#check Kaprekar.realized
#check Kaprekar.parts_inj
#check Kaprekar.double_step
#check Kaprekar.orbit
#check Kaprekar.exact_test
#check Kaprekar.sigma_spec
#check Kaprekar.sigma_dvd
#check Kaprekar.signal
#check Kaprekar.bound
#check Kaprekar.factor
#check Kaprekar.certify
#check Kaprekar.stable
#check Kaprekar.mirror
#check Kaprekar.reduced
#check Kaprekar.Circuit.alternative
#check Kaprekar.Circuit.factorization
#check Kaprekar.classification
#check Kaprekar.Member.unique
#check Kaprekar.Member.period
#check Kaprekar.admissible_iff
#check Kaprekar.conjecture
#check Kaprekar.converse
#check Kaprekar.primitive_iff
#check Kaprekar.all_regular
#check Kaprekar.test_integer
#check Kaprekar.length_integer
#check Kaprekar.sharp_length
#check Kaprekar.fixed_regular
#check Kaprekar.periods
#check Kaprekar.codes_count
#check Kaprekar.count_members
#check Kaprekar.count_primitive
#print axioms Kaprekar.digits_length
#print axioms Kaprekar.digits_valid
#print axioms Kaprekar.val_bound
#print axioms Kaprekar.digits_val
#print axioms Kaprekar.val_digits
#print axioms Kaprekar.down_length
#print axioms Kaprekar.down_valid
#print axioms Kaprekar.down_counts
#print axioms Kaprekar.idx_size
#print axioms Kaprekar.delta_bound
#print axioms Kaprekar.T_bound
#print axioms Kaprekar.val_append
#print axioms Kaprekar.Cut.cat
#print axioms Kaprekar.one_digit
#print axioms Kaprekar.band
#print axioms Kaprekar.strip_sub
#print axioms Kaprekar.result_valid
#print axioms Kaprekar.result_hist
#print axioms Kaprekar.ribbon
#print axioms Kaprekar.packed_size
#print axioms Kaprekar.packed_inj
#print axioms Kaprekar.Good.odd
#print axioms Kaprekar.Good.lower
#print axioms Kaprekar.Good.regular
#print axioms Kaprekar.Good.primitive
#print axioms Kaprekar.Good.branch
#print axioms Kaprekar.step
#print axioms Kaprekar.Good.iter
#print axioms Kaprekar.output
#print axioms Kaprekar.region1
#print axioms Kaprekar.region2
#print axioms Kaprekar.region3
#print axioms Kaprekar.region4
#print axioms Kaprekar.region5
#print axioms Kaprekar.region6
#print axioms Kaprekar.transition
#print axioms Kaprekar.perm2
#print axioms Kaprekar.perm3
#print axioms Kaprekar.Same.refl
#print axioms Kaprekar.Same.symm
#print axioms Kaprekar.Same.trans
#print axioms Kaprekar.Same.scale
#print axioms Kaprekar.scale_mul
#print axioms Kaprekar.scale_one
#print axioms Kaprekar.scale_sign
#print axioms Kaprekar.Good.three
#print axioms Kaprekar.abc
#print axioms Kaprekar.realized
#print axioms Kaprekar.parts_inj
#print axioms Kaprekar.Good.decode
#print axioms Kaprekar.negval
#print axioms Kaprekar.Good.decode_neg
#print axioms Kaprekar.oriented
#print axioms Kaprekar.twice
#print axioms Kaprekar.opposite
#print axioms Kaprekar.double_step
#print axioms Kaprekar.orbit
#print axioms Kaprekar.exact_test
#print axioms Kaprekar.finite_power
#print axioms Kaprekar.sigma_spec
#print axioms Kaprekar.sigma_le
#print axioms Kaprekar.sign.diff
#print axioms Kaprekar.sigma_dvd
#print axioms Kaprekar.signal
#print axioms Kaprekar.bound
#print axioms Kaprekar.fixes_gcd
#print axioms Kaprekar.fixes_one
#print axioms Kaprekar.three_slots
#print axioms Kaprekar.stabilizer
#print axioms Kaprekar.short
#print axioms Kaprekar.factor
#print axioms Kaprekar.short_cut
#print axioms Kaprekar.short_zero
#print axioms Kaprekar.certificate
#print axioms Kaprekar.slice0
#print axioms Kaprekar.slice1
#print axioms Kaprekar.slice2
#print axioms Kaprekar.slice3
#print axioms Kaprekar.slice4
#print axioms Kaprekar.slice5
#print axioms Kaprekar.slice6
#print axioms Kaprekar.slice7
#print axioms Kaprekar.certify
#print axioms Kaprekar.Loop.now
#print axioms Kaprekar.Loop.shift
#print axioms Kaprekar.Loop.pred
#print axioms Kaprekar.Loop.map
#print axioms Kaprekar.stable
#print axioms Kaprekar.mirror
#print axioms Kaprekar.cert_next
#print axioms Kaprekar.branch_eq
#print axioms Kaprekar.reduce_move
#print axioms Kaprekar.reduced
#print axioms Kaprekar.repack
#print axioms Kaprekar.Active.growth
#print axioms Kaprekar.Circuit.basic
#print axioms Kaprekar.Circuit.conserved
#print axioms Kaprekar.Active.parity
#print axioms Kaprekar.Circuit.alternative
#print axioms Kaprekar.Active.down
#print axioms Kaprekar.Circuit.down
#print axioms Kaprekar.doubled.mass
#print axioms Kaprekar.doubled.pack
#print axioms Kaprekar.Circuit.factorization
#print axioms Kaprekar.iterate_pack
#print axioms Kaprekar.period_pack
#print axioms Kaprekar.packed_cycle
#print axioms Kaprekar.classification
#print axioms Kaprekar.F_size
#print axioms Kaprekar.F_iter_size
#print axioms Kaprekar.T_idx
#print axioms Kaprekar.delta_iter
#print axioms Kaprekar.Reg.member
#print axioms Kaprekar.Member.reg
#print axioms Kaprekar.Loop.unique
#print axioms Kaprekar.Member.unique
#print axioms Kaprekar.Member.period
#print axioms Kaprekar.PrimitiveMember.member
#print axioms Kaprekar.Member.lift
#print axioms Kaprekar.admissible_iff
#print axioms Kaprekar.conjecture
#print axioms Kaprekar.converse
#print axioms Kaprekar.primitive_iff
#print axioms Kaprekar.all_regular
#print axioms Kaprekar.period_integer
#print axioms Kaprekar.test_integer
#print axioms Kaprekar.length_integer
#print axioms Kaprekar.sharp_length
#print axioms Kaprekar.stationary
#print axioms Kaprekar.fixed_regular
#print axioms Kaprekar.exact_length
#print axioms Kaprekar.periods
#print axioms Kaprekar.matching
#print axioms Kaprekar.split_bijective
#print axioms Kaprekar.three_more
#print axioms Kaprekar.six_more
#print axioms Kaprekar.count_pairs
#print axioms Kaprekar.ascending_valid
#print axioms Kaprekar.ascending_unique
#print axioms Kaprekar.ascending_all
#print axioms Kaprekar.codes_count
#print axioms Kaprekar.odd_factor
#print axioms Kaprekar.lift_integer
#print axioms Kaprekar.from_members
#print axioms Kaprekar.recover_member
#print axioms Kaprekar.count_members
#print axioms Kaprekar.count_primitive

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Digits", "Borrow", "States", "Regions", "Permutation", "Partitions", "Doubling", "Return", "Stabilizer", "Short", "Slices", "Loops", "Descent", "Classification", "Members", "Kay", "Fixed", "Counting", "Codes", "Enumeration"]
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
