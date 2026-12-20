import Linear

namespace Detect
namespace Lift

set_option maxHeartbeats 3000000 in
theorem routes : ∀ (s : Bool) (i j : Base) (d : Level),
    ∃ a z b : Base, i≠a ∧ a≠z ∧ z≠b ∧ b≠j ∧
      jump (jump (jump (jump (s,i,0) a) z) b) j = (s,j,d) := by decide

theorem step {x : V} {a : Base} (h : x.2.1 ≠ a) : jump x a ∈ net.N x :=
  (jump_iff _ _).mpr ⟨h.symm,rfl⟩

theorem zero_four (s : Bool) (i j : Base) (d : Level) :
    net.Four (s,i,0) (s,j,d) := by
  obtain ⟨a,z,b,x,y,w,t,h⟩ := routes s i j d
  rw [← h]
  exact ⟨jump (s,i,0) a,jump (jump (s,i,0) a) z,jump (jump (jump (s,i,0) a) z) b,
    net.reverse (step x),step y,net.reverse (step w),step t⟩

theorem close : net.Close Prod.fst := by
  rintro ⟨s,i,u⟩ ⟨t,j,v⟩ eq
  change s=t at eq
  subst t
  have a := four_move u (zero_four s i j (v-u))
  rwa [zero_start,return_start] at a

theorem diameter : net.DiameterLE 5 := (Graph.diameter cubic bip).mpr close

theorem minimum : net.Minimum 54 := by
  have e := (Graph.extremal cubic linear bip).mpr diameter
  rwa [size] at e

end Lift
end Detect
