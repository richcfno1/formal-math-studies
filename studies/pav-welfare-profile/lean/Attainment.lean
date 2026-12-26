import Approximation

/-! Ordinary integer electorates can fail to realize the exact infimum.
Only marginal weights at minimizing indices matter for attainment. -/

namespace Approval
open Finset
noncomputable section

variable {a : ℕ → ℝ} {r d s : ℕ}

def RationalShare (x : ℝ) : Prop := ∃ b t : ℕ, 0 < b ∧ (t : ℝ) = b * x

theorem ratio_rational {x : ℝ} (h : x ∈ ratios a r d) : RationalShare x := by
  obtain ⟨C,V,_,_,_,A,W,U,_,_,_,hu,rfl⟩ := h
  have hcast (T : Finset C) : (↑(∑ v, count T (A v)) : ℝ) = welfare A T := by
    simp [welfare]
  refine ⟨∑ v, count U (A v), ∑ v, count W (A v), ?_, ?_⟩
  · exact Nat.cast_pos.mp ((hcast U).symm ▸ hu)
  rw [hcast, hcast, mul_div_cancel₀ _ hu.ne']

theorem contact_rational (ha : Regular a) (hd : 0 < d) (hs : s ≤ d+r)
    (ht : piece a r d s < 1) (hq : RationalShare (piece a r d s)) :
    RationalShare (a s) := by
  obtain ⟨b,t,hb,hm⟩ := hq
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ht' : (t : ℝ) < b := hm.trans_lt (mul_lt_of_lt_one_right hb' ht)
  have hlt : s < d+r := by
    by_contra! he
    rw [le_antisymm hs he, piece, div_lt_iff₀ (den_pos hd _ _ (ha.2.1 _))] at ht
    simp [num,den] at ht
  let m := min r s
  let B := b * (d+r-s) - t * (r-m)
  let T := t * (d+m) - b*s
  have hm' : (t : ℝ) * den r d s (a s) = b * num r d s (a s) := by
    rw [hm,piece,mul_assoc,div_mul_cancel₀ _ (den_pos hd _ _ (ha.2.1 _)).ne']
  have hpos : t * (r-m) < b * (d+r-s) := by
    have htb : t < b := Nat.cast_lt.mp ht'
    exact lt_of_le_of_lt (Nat.mul_le_mul_left t (show r-m ≤ d+r-s by unfold m; omega))
      (Nat.mul_lt_mul_of_pos_right htb (by omega))
  have hB : (B : ℝ) = (b : ℝ) * (d+r-s : ℝ) - (t : ℝ) * (r-m : ℝ) := by
    unfold B
    rw [Nat.cast_sub hpos.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_add,
      Nat.cast_sub (show m ≤ r from min_le_left _ _)]
  have he : (t : ℝ) * (d+m : ℝ) - (b : ℝ) * s = (B : ℝ) * a s := by
    rw [hB]
    unfold den num at hm'
    unfold m
    linarith
  have hT : b*s ≤ t*(d+m) := by
    have hh := sub_nonneg.mp (he.symm ▸ (mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (ha.2.1 s)) :
      0 ≤ (t : ℝ) * (d+m : ℝ) - (b : ℝ) * s)
    exact_mod_cast hh
  refine ⟨B,T,Nat.sub_pos_of_lt hpos,?_⟩
  unfold T
  rw [Nat.cast_sub hT, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, he]

theorem attainment_iff (ha : Regular a) (hd : 0 < d) (ht : profile a r d < 1) :
    profile a r d ∈ ratios a r d ↔
      ∀ s ≤ d+r, piece a r d s = profile a r d → RationalShare (a s) := by
  constructor
  · intro hv s hs he
    exact contact_rational ha hd hs (he.trans_lt ht) (he.symm ▸ ratio_rational hv)
  · intro h
    obtain ⟨s,hs,he⟩ := profile_attained a r d
    obtain ⟨b,t,hb,hm⟩ := h s hs he
    exact he ▸ piece_attained ha hd hs hb hm

/-- For two seats, a single arbitrary marginal already exhibits this
arithmetic obstruction. -/
theorem two_seats (ha : Regular a) (h : a 1 < 1) :
    profile a 0 2 = (1 + a 1) / 2 ∧
    (profile a 0 2 ∈ ratios a 0 2 ↔ RationalShare (a 1)) := by
  have hmid : piece a 0 2 1 = (1 + a 1) / 2 := by norm_num [piece, num, den]
  have he : piece a 0 2 1 = profile a 0 2 := by
    refine le_antisymm ((admissible ha (by decide : 0 < 2)).mpr ?_)
      (profile_le _ (by decide))
    intro i hi
    rw [hmid]
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases he with rfl | rfl | rfl <;> norm_num [num, den, ha.1] <;> linarith
  refine ⟨he.symm.trans hmid, ?_, ?_⟩
  · intro hv
    exact (attainment_iff ha (by decide) (he.symm.trans_lt (hmid.trans_lt (by linarith)))).mp
      hv _ (by decide) he
  · rintro ⟨b,t,hb,hm⟩
    exact he ▸ piece_attained ha (by decide) (by decide) hb hm

end
end Approval
