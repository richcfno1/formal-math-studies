import RHCompare

/-! # A sharp energy deficit and its first positive layer -/

namespace Rook
open Finset
noncomputable section
variable {n : ℕ} {b c : Board n} {M L : Multiset ℤ}

def GapOne (M L : Multiset ℤ) : Prop :=
  ∃ x : ℤ, ∃ W : Multiset ℤ, Valid W ∧
    M = x ::ₘ (x+2) ::ₘ W ∧ L = (x+1) ::ₘ (x+1) ::ₘ W

theorem energy_step (hs : Shift M L) :
    energy L + 2 ≤ energy M ∧
      (energy M = energy L + 2 ↔ GapOne M L) := by
  obtain ⟨x,y,V,hxy,hv,rfl,rfl⟩ := hs
  have he : energy (x ::ₘ y ::ₘ V) =
      energy ((x+1) ::ₘ (y-1) ::ₘ V) + 2*(y-x-1) := by
    simp only [energy,Multiset.map_cons,Multiset.sum_cons]
    ring
  refine ⟨by omega,fun h => ⟨x,V,hv,by rw [show y=x+2 by omega],
    by rw [show y-1=x+1 by omega]⟩, ?_⟩
  rintro ⟨a,T,_,ht,hu⟩
  rw [ht,hu]
  simp only [energy,Multiset.map_cons,Multiset.sum_cons]
  ring

theorem energy_drop (hm : Valid M) (hl : Valid L) (ho : Wider M L) (hne : M ≠ L) :
    energy L + 2 ≤ energy M ∧ (energy M = energy L + 2 ↔ GapOne M L) := by
  induction M using WellFounded.induction (measure fun T => (energy T).toNat).wf with
  | h M ih =>
    obtain ⟨T,hs,ht⟩ := directed_step hm hl ho hne
    by_cases he : T = L
    · subst T; exact energy_step hs
    have := (energy_step hs).1
    have := (ih T (step_energy hs) (step_valid hm hs) ht he).1
    refine ⟨by omega,fun _ => by omega,?_⟩
    rintro ⟨a,W,_,rfl,rfl⟩
    simp only [energy,Multiset.map_cons,Multiset.sum_cons]
    ring

theorem square_gap (hb : Ferrers b) (hc : Ferrers c) (he : area b = area c) :
    score c square - score b square =
      ((n-2).factorial:ℝ) * ((energy (roots b):ℝ) - energy (roots c)) := by
  obtain ⟨a,ha,ha',hf⟩ := maximum_exists hb
  have hv : ConvexCost square := fun j => (second_square j).symm ▸ (show (0:ℝ) ≤ 2 by norm_num)
  have hh := (convex_order hb ha (final_order hb ha ha'.symm hf) hv).2.2
  have hh' := (convex_order hc ha (final_order hc ha (ha'.trans he).symm hf) hv).2.2
  linarith

theorem curvature_bound (hb : Ferrers b) (hc : Ferrers c) (ho : Wider (roots b) (roots c))
    {f : ℕ → ℝ} {a : ℝ} (hf : ∀ j, 2*a ≤ second f j) :
    a * ((n-2).factorial:ℝ) * ((energy (roots b):ℝ) - energy (roots c)) ≤
      score c f - score b f := by
  have hv : ConvexCost (fun j => f j - a * square j) := by
    intro j
    have he : second (fun i => f i - a*square i) j = second f j - a*second square j := by
      unfold second
      ring
    rw [he, second_square]
    linarith [hf j]
  obtain ⟨hl,_,he⟩ := convex_order hb hc ho hv
  rw [sub_score,sub_score] at hl
  rw [mul_assoc, ← he]
  linarith

theorem first_layer (hb : Ferrers b) (hc : Ferrers c) (he : area b = area c)
    (hfin : Final (roots c)) (hnot : ¬Final (roots b)) :
    2 * ((n-2).factorial:ℝ) ≤ score c square - score b square ∧
    (score c square - score b square = 2 * ((n-2).factorial:ℝ) ↔ GapOne (roots b) (roots c)) := by
  have hne : roots b ≠ roots c := fun h => hnot (h.symm ▸ hfin)
  have hd := energy_drop (valid_roots hb) (valid_roots hc) (final_order hb hc he hfin) hne
  have hp : 0 < ((n-2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [square_gap hb hc he, mul_comm (2:ℝ),mul_le_mul_iff_right₀ hp,mul_right_inj' hp.ne']
  rw [le_sub_iff_add_le,sub_eq_iff_eq_add,add_comm (2:ℝ)]
  exact_mod_cast hd

/-- A witness for every size at least three. -/
theorem sharp_gap (n : ℕ) :
    ∃ b c : Board (n+3), Ferrers b ∧ Ferrers c ∧ area b = area c ∧
    Final (roots c) ∧ ¬ Final (roots b) ∧
    score c square - score b square = 2 * ((n+1).factorial:ℝ) := by
  let W := Multiset.replicate (n+1) (0:ℤ)
  have hw (x : ℤ) : x ∈ W ↔ x = 0 := by simp only [W, Multiset.mem_replicate]; omega
  have hv : Valid W := by intro x hx y hy; rw [hw] at hx ⊢; omega
  have hm : Valid ((-1:ℤ) ::ₘ 1 ::ₘ W) := by
    intro x hx y hy
    simp only [Multiset.mem_cons, hw] at hx ⊢
    omega
  have hl : Valid ((0:ℤ) ::ₘ 0 ::ₘ W) := by
    intro x hx y hy
    simp only [Multiset.mem_cons, hw] at hx ⊢
    omega
  obtain ⟨b,hb,eb⟩ := realization hm (n := n+3) (by simp [W])
  obtain ⟨c,hc,ec⟩ := realization hl (n := n+3) (by simp [W])
  have he : area b = area c := by
    have hs : (roots b).sum = (roots c).sum := by rw [eb,ec]; simp
    rw [roots_sum,roots_sum] at hs
    omega
  have hfin : Final (roots c) := by
    rw [ec]
    intro x hx y hy _ _
    simp only [Multiset.mem_cons, hw] at hx hy
    omega
  have hn : ¬ Final (roots b) := by
    intro hh
    have hx := final_unique (valid_roots hb) (valid_roots hc) hh hfin
      (by rw [roots_card,roots_card]) (by rw [roots_sum,roots_sum,he])
    have : (-1:ℤ) ∈ roots c := by rw [← hx, eb]; simp
    simp [ec,hw] at this
  refine ⟨b,c,hb,hc,he,hfin,hn,?_⟩
  have hh := (first_layer hb hc he hfin hn).2.mpr ⟨-1,W,hv,eb,ec⟩
  exact hh

end
end Rook
