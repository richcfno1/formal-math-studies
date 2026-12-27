import Attainment

/-! An exact packing threshold, with an explicit feasible array below it. -/

noncomputable section
namespace Stencil

def trial (q L : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (L + (i.val:ℝ)*((q^n-L)/(n+1:ℝ))) / q^i.val

variable {q L : ℝ} {n : ℕ}

theorem feasible_below (hq : RangeOK q) (hL : 0 < L) (h : L < q^n) :
    trial q L n ∈ Design q L (0 : Fin (n+1)) := by
  let d := (q^n-L)/(n+1:ℝ)
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  have he : (n+1:ℝ)*d = q^n-L := mul_div_cancel₀ _ (by positivity)
  have ht (i : Fin (n+1)) : L + (i.val:ℝ)*d ≤ q^n := by
    have hi : (i.val:ℝ) < (n:ℝ)+1 := by exact_mod_cast i.isLt
    linarith [mul_lt_mul_of_pos_right hi hd]
  have hp (i : Fin (n+1)) : 0 < q^i.val := pow_pos hq.1 _
  refine ⟨by simp [trial],?_,?_⟩
  · intro i
    change L ≤ (_ + _*d)/_ ∧ (_ + _*d)/_ ≤ 1
    rw [le_div_iff₀ (hp i),div_le_iff₀ (hp i),one_mul]
    constructor
    · have hh := mul_le_of_le_one_right hL.le (pow_le_one₀ hq.1.le hq.2 (n := i.val))
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hd.le]
    exact (ht i).trans (pow_le_pow_of_le_one hq.1.le hq.2 (Nat.le_of_lt_succ i.isLt))
  intro i j hij
  change (L+(i.val:ℝ)*d)/q^i.val < q*((L+(j.val:ℝ)*d)/q^j.val)
  rw [← mul_div_assoc q,div_lt_div_iff₀ (hp i) (hp j)]
  have hh : q^j.val ≤ q^(i.val+1) := pow_le_pow_of_le_one hq.1.le hq.2 hij
  have hl : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  have hz : L + (i.val:ℝ)*d < L + (j.val:ℝ)*d := by
    linarith [mul_lt_mul_of_pos_right hl hd]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity))
  have ht' := mul_lt_mul_of_pos_right hz (pow_pos hq.1 (i.val+1))
  rw [pow_succ] at ht' ⊢
  linarith only [ht']

theorem feasible_only (hq : RangeOK q) (hn : 0 < n) {x : Nodes (Fin (n+1))}
    (hx : x ∈ Design q L (0 : Fin (n+1))) : L < q^n := by
  have hh (i : ℕ) (hi : i ≤ n) : L ≤ q^i * x ⟨i,Nat.lt_succ_of_le hi⟩ := by
    induction i with
    | zero => simpa using (hx.2.1 0).1
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := hx.2.2 ⟨i,by omega⟩ ⟨i+1,by omega⟩ (by exact Nat.lt_succ_self i)
      have h₃ := mul_lt_mul_of_pos_left h₂ (pow_pos hq.1 i)
      rw [pow_succ,mul_assoc]
      exact h₁.trans h₃.le
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ho := hx.2.2 ⟨m,by omega⟩ ⟨m+1,by omega⟩ (by exact Nat.lt_succ_self m)
  have hb := (hh m (by omega)).trans_lt (mul_lt_mul_of_pos_left ho (pow_pos hq.1 m))
  rw [← mul_assoc,← pow_succ] at hb
  exact hb.trans_le (mul_le_of_le_one_right (pow_pos hq.1 _).le (hx.2.1 _).2)

theorem feasible_iff (hq : RangeOK q) (hL : 0 < L) (hn : 0 < n) :
    (Design q L (0 : Fin (n+1))).Nonempty ↔ L < q^n := by
  constructor
  · rintro ⟨x,hx⟩
    exact feasible_only hq hn hx
  exact fun h => ⟨_,feasible_below hq hL h⟩

end Stencil
