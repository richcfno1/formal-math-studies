import URT.Rows

namespace URT.Layout
variable {n : Nat} (g : Layout n)

theorem forward {i p r : Nat} (hr : 0 < r) (hp : r ≤ p)
    (h : Fwd g.word i p r) : g.A*r ≤ p := by
  have one := h 0 hr
  rw [Nat.add_zero,Nat.add_zero] at one
  by_cases first : r=1
  · rw [first,Nat.mul_one]
    exact g.letter_gap (by omega) one
  by_cases some : ∃ j, j<r ∧ 2*(n+1)≤g.word (i+j)
  · obtain ⟨s,hs,rfl⟩ := g.distance (by omega) (by omega) h some
    apply Nat.mul_le_mul_left
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨t,cov⟩ := g.coverage i s hs
    obtain ⟨j,hj,ne⟩ := g.clock.avoid t s hs
    obtain ⟨b,hb,l,u⟩ := cov j hj
    let z := g.start (t+j)+2*b
    have same := h (z-i) (by unfold z; omega)
    rw [Nat.add_right_comm i _ (z-i),show i+(z-i)=z by unfold z; omega] at same
    have agree := (g.same_row (t+j) b ((n+1)*s) hb same).2
    rw [← Nat.mul_assoc] at agree
    exact ne (g.jump_turn _ _ agree)
  have two : r = 2 := by
    obtain ⟨j,hj,hf⟩ := g.three_have i
    have : ¬j<r := fun l => some ⟨j,l,hf⟩
    omega
  rw [two]
  exact g.aa_gap (by omega)
    (Nat.lt_of_not_ge (fun e => some ⟨0,hr,e⟩))
    (Nat.lt_of_not_ge (fun e => some ⟨1,by omega,e⟩)) one
    (h 1 (by omega))

end URT.Layout
