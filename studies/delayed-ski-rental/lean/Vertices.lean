import Policies
/-! At the critical point, extremal laws correspond exactly to binary
profiles. Varying one profile coordinate moves along a line segment even
though varying several generally does not. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

variable {z A B : ℕ → ℝ} {t : ℝ}

def Blend (b : ℕ) (t : ℝ) (x y z : ℕ → ℝ) : Prop :=
  ∀ i ≤ b, x i = (1-t)*y i + t*z i

def Vertex (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t y z, 0 < t → t < 1 →
    Pack b L r y → mass y (b+1) = 1 → Pack b L r z → mass z (b+1) = 1 →
    Blend b t x y z → ∀ i ≤ b, x i = y i

theorem prior_congr (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ)
    (he : ∀ j < i, x j = y j) :
    prior b L r x i = prior b L r y i :=
  sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]

theorem prior_blend (b : ℕ) (L : ℕ → ℕ → ℝ) (r : ℝ)
    (he : ∀ j < i, x j = (1-t)*y j + t*z j) :
    prior b L r x i = (1-t)*prior b L r y i + t*prior b L r z i := by
  rw [prior,prior,prior,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [he j (mem_range.mp hj)]
  ring

theorem binary_extreme (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (hx : Pack b L r x) (hm : mass x (b+1) = 1)
    (he : ∀ i ≤ b, encode b L r x i = 0 ∨ encode b L r x i = 1) :
    Vertex b L r x := by
  intro t y z ht ht' hy _ hz _ hmix i hi
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hu := sub_pos.mpr ht'
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hf := strict_free l hb hc hx hm hi
    have hmix' := hmix i hi
    rcases he i hi with h0 | h1
    · have hv := (encode_pos l hb hc hx hm hi).not.mp (not_lt.mpr h0.le)
      have hx0 := le_antisymm (not_lt.mp hv) (hx.pos i hi)
      rw [hx0] at hmix' ⊢
      exact (hy.pos i hi).eq_of_not_lt fun h =>
        (add_pos_of_pos_of_nonneg (mul_pos hu h)
          (mul_nonneg ht.le (hz.pos i hi))).ne hmix'
    · have hu' := prior_blend b L r (i := i) (fun j hj =>
        hmix j (hj.le.trans hi))
      have hrow : row b L r x i = (1-t)*row b L r y i + t*row b L r z i := by
        rw [row_split l hi, row_split l hi, row_split l hi, hu', hmix']
        ring
      rw [encode, div_eq_iff hf.ne', one_mul,free] at h1
      have hx' : row b L r x i = rhs r i := by
        rw [row_split l hi,h1,add_sub_cancel]
      have hy' := (hy.fits i hi).eq_of_not_lt fun h =>
        (show False from by
          linarith only [hx',hrow,mul_lt_mul_of_pos_left h hu,
            mul_le_mul_of_nonneg_left (hz.fits i hi) ht.le])
      rw [row_split l hi,prior_congr b L r (x := x) (y := y)
        (fun j hj => ih j hj (hj.le.trans hi))] at hx'
      rw [row_split l hi] at hy'
      exact mul_left_cancel₀ hp.ne' (add_left_cancel (hx'.trans hy'.symm))

def flip (A : ℕ → ℝ) (k : ℕ) (t : ℝ) (i : ℕ) := if i = k then t else A i

theorem flip_profile (ha : Profile b L r A) (hi : i ≤ b) (h₀ : 0 < A i)
    (h₁ : A i < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) : Profile b L r (flip A i t) := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj hp => ?_,fun j hj hp => ?_⟩
  · unfold flip
    split
    · exact ht
    · exact ha.lo j hj
  · unfold flip
    split
    · exact ht'
    · exact ha.hi j hj
  · have hn : j ≠ i := fun e => by subst j; exact h₁.ne (ha.active i hi hp)
    rw [flip,ite_eq_right hn]
    exact ha.active j hj hp
  · unfold flip at hp
    split at hp
    · subst j
      exact ha.tight i hi h₀
    · exact ha.tight j hj hp

theorem profile_equation (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (ha : Profile b L r A) (hi : i ≤ b) :
    b * fill b L r A i = A i * free b L r (fill b L r A) i := by
  obtain ⟨hx,hm⟩ := critical_policy l hb hc ha
  exact (div_eq_iff (strict_free l hb hc hx hm hi).ne').mp (encode_fill l hb hc ha hi)

theorem profile_congr (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (ha : Profile b L r A) (hb' : Profile b L r B)
    (hi : i ≤ b) (he : ∀ j ≤ i, A j = B j) :
    fill b L r A i = fill b L r B i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr hb).ne'
    rw [profile_equation l hb hc ha hi,profile_equation l hb hc hb' hi,he i le_rfl,free,free]
    congr 2
    exact prior_congr b L r fun j hj => ih j hj (hj.le.trans hi) (fun k hk =>
      he k (hk.trans hj.le))

theorem profile_segment (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (ha : Profile b L r A) {k : ℕ} (hk : k ≤ b) (h₀ : 0 < A k) (h₁ : A k < 1) :
    Blend b (A k) (fill b L r A) (fill b L r (flip A k 0)) (fill b L r (flip A k 1)) := by
  let x := fill b L r A
  let y := fill b L r (flip A k 0)
  let z := fill b L r (flip A k 1)
  have hy := flip_profile ha hk h₀ h₁ le_rfl zero_le_one
  have hz := flip_profile ha hk h₀ h₁ zero_le_one le_rfl
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  intro i hi
  change x i = (1-A k)*y i + A k*z i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply mul_left_cancel₀ hp.ne'
    have h₁' : b*x i = A i * free b L r x i := profile_equation l hb hc ha hi
    have h₂' : b*y i = flip A k 0 i * free b L r y i := profile_equation l hb hc hy hi
    have h₃' : b*z i = flip A k 1 i * free b L r z i := profile_equation l hb hc hz hi
    rw [h₁',mul_add,mul_left_comm (b:ℝ) (1-A k),mul_left_comm (b:ℝ) (A k),h₂',h₃']
    by_cases he : i = k
    · subst i
      have hf : prior b L r x k = prior b L r z k :=
        prior_congr b L r fun j hj => profile_congr l hb hc ha hz (hj.le.trans hk)
          (fun u hu => (ite_eq_right (hu.trans_lt hj).ne).symm)
      rw [free,free,free,hf,show flip A k 0 k = 0 from ite_eq_left rfl,
        show flip A k 1 k = 1 from ite_eq_left rfl]
      ring
    · have hv := prior_blend b L r (i := i) (fun j hj => ih _ hj (hj.le.trans hi))
      rw [show flip A k 0 i = A i from ite_eq_right he,
        show flip A k 1 i = A i from ite_eq_right he,free,free,free,hv]
      ring

theorem vertex_iff (l : Law b L) (hb : 0 < b) (hc : Critical b L r)
    (ha : Profile b L r A) :
    Vertex b L r (fill b L r A) ↔ ∀ i ≤ b, A i = 0 ∨ A i = 1 := by
  constructor
  · intro hv i hi
    rcases (ha.lo i hi).eq_or_lt with h | h₀
    · exact Or.inl h.symm
    rcases (ha.hi i hi).eq_or_lt with h | h₁
    · exact Or.inr h
    have hy := flip_profile ha hi h₀ h₁ le_rfl zero_le_one
    have hz := flip_profile ha hi h₀ h₁ zero_le_one le_rfl
    obtain ⟨h₁y,h₂y⟩ := critical_policy l hb hc hy
    obtain ⟨h₁z,h₂z⟩ := critical_policy l hb hc hz
    have hxy := hv _ _ _ h₀ h₁ h₁y h₂y h₁z h₂z (profile_segment l hb hc ha hi h₀ h₁) i hi
    have hpos := (profile_support l hb hc ha hi).mpr h₀
    rw [hxy,fill_inactive l hb hc.1 hy hi (ite_eq_left rfl)] at hpos
    exact (lt_irrefl _ hpos).elim
  · intro h
    obtain ⟨hx,hm⟩ := critical_policy l hb hc ha
    apply binary_extreme l hb hc hx hm
    intro i hi
    rw [encode_fill l hb hc ha hi]
    exact h i hi

end Ski
