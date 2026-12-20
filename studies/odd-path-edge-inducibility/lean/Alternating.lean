import Enumeration

/-! The alternating construction and an exact evaluation of both counts. -/
namespace OddPaths
open Finset
noncomputable section
variable {k r t : ℕ}

def alt (t i : ℕ) := if i%2=0 then t else 1
def parts (k t : ℕ) : Sizes k := fun i => alt t i.val

theorem sum_alt (r t : ℕ) : (∑ i : Fin (2*r), alt t i.val) = r*(t+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    have p : alt t (2*r) = t := ite_eq_left (by omega)
    have q : alt t (2*r+1) = 1 := ite_eq_right (by omega)
    rw [p,q]; ring

theorem prod_alt (r t : ℕ) : (∏ i : Fin (2*r), alt t i.val) = t^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    have p : alt t (2*r) = t := ite_eq_left (by omega)
    have q : alt t (2*r+1) = 1 := ite_eq_right (by omega)
    rw [p,q,pow_succ,mul_one]

theorem adjacent_product (e : k+1=2*r) (t : ℕ) (i : Slot k) :
    parts k t i * parts k t (i+1) = t := by
  simp only [parts,alt,Fin.val_add_one]
  by_cases j : i = Fin.last k
  · rw [ite_eq_left j]
    have l : i.val = k := by rw [j,Fin.val_last]
    rw [ite_eq_right (show i.val%2 ≠ 0 by omega)]
    simp
  · rw [ite_eq_right j]
    by_cases j : i.val%2=0
    · rw [ite_eq_left j,ite_eq_right (show (i.val+1)%2 ≠ 0 by omega),mul_one]
    · rw [ite_eq_right j,ite_eq_left (show (i.val+1)%2 = 0 by omega),one_mul]

theorem parts_sum (e : k+1=2*r) (t : ℕ) : ∑ i, parts k t i = r*(t+1) := by
  change (∑ i : Fin (k+1), alt t i.val) = _
  rw [e,sum_alt]

theorem parts_prod (e : k+1=2*r) (t : ℕ) : ∏ i, parts k t i = t^r := by
  change (∏ i : Fin (k+1), alt t i.val) = _
  rw [e,prod_alt]

theorem rotate_sum (s : Sizes k) : ∑ i, s (i+1) = ∑ i, s i := by
  let u : Slot k → Slot k := fun i => i+1
  have b : Function.Bijective u := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => add_right_cancel h,rfl⟩
  exact Fintype.sum_equiv (Equiv.ofBijective _ b) (fun i => s (i+1)) s (fun _ => rfl)

theorem construction_size (h : 4 ≤ k) (e : k+1=2*r) (t : ℕ) :
    (cycle (parts k t) h).size = (k+1)*t := by
  rw [cycle_size]
  simp only [adjacent_product e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem construction_count (h : 4 ≤ k) (e : k+1=2*r) (p : 0<t) :
    (cycle (parts k t) h).copies k = r*(t+1)*t^(r-1) := by
  let s := parts k t
  have m (a : Slot k) : (∏ i ∈ univ.erase a, s i) * t = s (a+1) * t^r := by
    calc
      _ = (∏ i ∈ univ.erase a, s i) * (s a * s (a+1)) := by rw [show s a * _ = t from adjacent_product e t a]
      _ = (∏ i, s i) * s (a+1) := by rw [← mul_assoc, prod_erase_mul _ _ (mem_univ a)]
      _ = _ := by rw [mul_comm,show (∏ i, s i) = t^r from parts_prod e t]
  apply Nat.eq_of_mul_eq_mul_right p
  rw [exact_count,sum_mul]
  change (∑ a, (∏ i ∈ univ.erase a, s i) * t) = _
  simp only [m]
  rw [← sum_mul,rotate_sum,show (∑ i, s i) = r*(t+1) from parts_sum e t]
  rw [mul_assoc (r*(t+1)),← pow_succ,show r-1+1=r by omega]

end
end OddPaths
