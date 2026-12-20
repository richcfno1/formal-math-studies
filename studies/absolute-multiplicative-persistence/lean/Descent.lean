import Height

namespace Lamont

variable {b n q r : ℕ}

/-- The full prefix has two or more digits. -/
theorem deep_drop (hqb : b < q) (hr : 0 < r) (hrb : r ≤ b) :
    product b (q*b+r) + b*(b+1) ≤ q*b+r := by
  rw [product_step hr hrb]
  have hh := product_drop (by omega : 0 < b) hqb
  nlinarith [Nat.mul_le_mul_right r hh]

theorem relative_drop (hb : 0 < b) (hn : b < n) :
    (b+1)*product b n ≤ b*n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (lt_trans hb hn)
    have hq : 0 < q := by by_contra! hc; simp [Nat.eq_zero_of_le_zero hc] at hn; omega
    rw [product_step hr hrb]
    by_cases h : q ≤ b
    · rw [product_small hq h]
      nlinarith [Nat.mul_le_mul_left b (Nat.mul_le_mul_left q hrb),
        Nat.mul_le_mul_right r h]
    have he := ih q (by nlinarith) (by omega)
    nlinarith [Nat.mul_le_mul_right r he, Nat.mul_le_mul_left (b*q) hrb]

theorem cubic_drop (hb : 0 < b) (hn : b*(b+1) < n) :
    product b n ^ 2 ≤ (n - product b n) ^ 3 := by
  obtain ⟨q,r,hr,hrb,rfl⟩ := split hb (by omega : 0 < n)
  have hq : b < q := by by_contra! hc; nlinarith
  have h := deep_drop hq hr hrb
  have hl := relative_drop hb (show b < q*b+r by nlinarith)
  have he : q*b+r-product b (q*b+r)+product b (q*b+r)=q*b+r :=
    Nat.sub_add_cancel (by omega)
  let d := q*b+r-product b (q*b+r)
  have hd : b^2 ≤ d := by unfold d; nlinarith
  have hd' : product b (q*b+r) ≤ b*d := by unfold d; nlinarith [congrArg (b*·) he]
  calc
    product b (q*b+r)^2 ≤ (b*d)^2 := Nat.pow_le_pow_left hd' _
    _ = b^2 * d^2 := by ring
    _ ≤ d * d^2 := Nat.mul_le_mul_right _ hd
    _ = d^3 := by ring

theorem unary (hn : 1 < n) : height 1 n = 1 := by
  have h : ∀ m : ℕ, product 1 m = 1 := by
    intro m
    induction m with
    | zero => simp [product,digits]
    | succ m ih =>
      simpa [ih] using product_step (q:=m) (b:=1) (r:=1) (by decide) le_rfl
  rw [step (by decide) hn,h,small le_rfl]

theorem large_gap (hb : 2 ≤ b) (hn : b*(b+1) < n)
    (m : ℕ) (hm : m*(m+1) ≤ product b n) :
    product b n + 2*(m+1) ≤ n := by
  obtain ⟨q,r,hr,hrb,rfl⟩ := split (by omega : 0 < b) (by omega : 0 < n)
  have hq : b < q := by by_contra! hc; nlinarith
  have h := deep_drop hq hr hrb
  have hl := relative_drop (by omega : 0 < b) (show b < q*b+r by nlinarith)
  by_cases hmb : 2*b ≤ m
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    nlinarith
  by_cases hb' : 3 ≤ b
  · nlinarith
  have : b = 2 := by omega
  subst b
  by_cases hq' : 2*(2+1) < q
  · have h' : product 2 q + 2*(2+1) ≤ q := by
      obtain ⟨s,t,ht,htb,rfl⟩ := split (by decide : 0 < 2) (by omega : 0 < q)
      exact deep_drop (by omega) ht htb
    rw [product_step hr hrb]
    nlinarith
  nlinarith

end Lamont
