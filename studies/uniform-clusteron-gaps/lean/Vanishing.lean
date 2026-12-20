import Proper

open Finset
namespace Clusteron
noncomputable section

variable {y : ℤ} {S : ℤ → Prop} {a b : K}

/-- Products normalized to have constant term one at infinity. -/
def Near (y : ℤ) (S : ℤ → Prop) (x : K) := Tiny y S (x-1)

theorem near_one : Near y S 1 := by
  rw [Near,sub_self]
  exact tiny_zero

theorem near_mul (ha : Near y S a) (hb : Near y S b) : Near y S (a*b) := by
  rw [Near,show a*b-1 = (a-1)*(b-1) + (a-1) + (b-1) by ring]
  exact tiny_add (tiny_add (tiny_mul ha hb) ha) hb

theorem near_times (ha : Near y S a) (hb : Tiny y S b) : Tiny y S (a*b) := by
  rw [show a*b = (a-1)*b+b by ring]
  exact tiny_add (tiny_mul ha hb) hb

theorem near_pow (ha : Near y S a) (m : ℕ) : Near y S (a^m) := by
  induction m with
  | zero => rw [pow_zero];exact near_one
  | succ m ih => rw [pow_succ];exact near_mul ih ha

theorem near_product (s : Finset ℕ) (f : ℕ → K)
    (H : ∀ i ∈ s, Near y S (f i)) : Near y S (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact near_one
  | insert a s h ih =>
    rw [prod_insert h]
    exact near_mul (H _ (mem_insert_self _ _)) (ih fun i hi => H _ (mem_insert_of_mem hi))

theorem ratio_near {k : ℤ} (hk : S k ∨ k = 0) :
    Near y S (lin y * (lin (y+k))⁻¹) := by
  rcases hk with hk | rfl
  · rw [Near,show lin y * (lin (y+k))⁻¹-1 =
        scalar (-(k:ℚ)) * (lin (y+k))⁻¹ by
      rw [← lin_shift y k,sub_mul,mul_inv_cancel₀ (lin_ne _)]]
    exact tiny_scale _ (tiny_recip _ hk)
  · rw [add_zero,mul_inv_cancel₀ (lin_ne _)]
    exact near_one

theorem A_near (n : ℕ) (j : ℤ)
    (H : ∀ i : ℕ, i < n-1 → S (j+i) ∨ j+i = 0) :
    Near y S (lin y^(n-1) * A n (y+j)) := by
  have hc : lin y^(n-1) = ∏ _i ∈ range (n-1), lin y := by simp
  rw [hc,A,← prod_mul_distrib]
  apply near_product
  intro i hi
  rw [add_assoc]
  exact ratio_near (H i (mem_range.mp hi))

theorem atom_pos {n r : ℕ} (hr : r ∈ Ico 1 n) (d : ℤ) (hd : 0 < d) :
    Tiny y (fun k => 0 < k) (lin y^(n-1) * atom n (y+d) r) := by
  rw [mem_Ico] at hr
  have ha := ratio_near (y := y) (S := fun k => 0 < k) (k := d) (by omega)
  have hb := ratio_near (y := y) (S := fun k => 0 < k) (k := d-1) (by omega)
  have h := near_times (near_mul (near_pow ha (r-1)) (near_pow hb (n-r)))
    (tiny_recip d hd)
  rw [atom,add_sub_assoc,show n-1 = (r-1)+(n-r) by omega,pow_add]
  convert h using 1
  rw [mul_pow,mul_pow]
  have he : ((lin (y+d))⁻¹)^r = ((lin (y+d))⁻¹)^(r-1) * (lin (y+d))⁻¹ := by
    rw [← pow_succ,Nat.sub_add_cancel hr.1]
  rw [he]
  ring

theorem atom_neg {n r : ℕ} (hr : r ∈ Ico 1 n) (d : ℤ) (hd : d ≤ 0) :
    Tiny y (fun k => k < 0) (lin y^(n-1) * atom n (y+d) r) := by
  rw [mem_Ico] at hr
  have ha := ratio_near (y := y) (S := fun k => k < 0) (k := d) (by omega)
  have hb := ratio_near (y := y) (S := fun k => k < 0) (k := d-1) (by omega)
  have h := near_times (near_mul (near_pow ha r) (near_pow hb (n-r-1)))
    (tiny_recip (d-1) (by omega))
  rw [atom,add_sub_assoc,show n-1 = r+(n-r-1) by omega,pow_add]
  convert h using 1
  rw [mul_pow,mul_pow]
  have he : ((lin (y+(d-1)))⁻¹)^(n-r) =
      ((lin (y+(d-1)))⁻¹)^(n-r-1) * (lin (y+(d-1)))⁻¹ := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he]
  ring

end
end Clusteron
