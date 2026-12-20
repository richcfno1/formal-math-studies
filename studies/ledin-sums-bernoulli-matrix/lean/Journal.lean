import Integral

namespace Ledin
noncomputable section
open Finset Polynomial
variable {m n j r : ℕ} {p q : ℚ[X]}

def Conjectures := ∀ M N c, Source M N c → C1 c ∧ C2 M ∧ C3 N ∧ C4 M ∧ C5 N

theorem identify {M N c : ℕ → ℚ} (h : Source M N c) :
    M=numbers U ∧ N=numbers V ∧ c=K := by
  have p := unique h exists_source
  exact ⟨funext fun m => (p m).1,funext fun m => (p m).2.1,funext fun m => (p m).2.2⟩

theorem journal : Conjectures := by
  intro M N c h
  obtain ⟨rfl,rfl,rfl⟩ := identify h
  exact ⟨first,second,third,fourth second,fifth third⟩

theorem integers {M N c : ℕ → ℚ} (h : Source M N c) (m : ℕ) :
    Integral (M m) ∧ Integral (N m) ∧ Integral (c m) := by
  obtain ⟨rfl,rfl,rfl⟩ := identify h
  obtain ⟨x,u⟩ := value_integral m 1
  obtain ⟨y,v⟩ := value_integral m 0
  rw [Int.cast_one] at u
  rw [Int.cast_zero] at v
  refine ⟨⟨(-1)^m*x,?_⟩,⟨(-1)^m*y,?_⟩,⟨-y,?_⟩⟩
  · rw [numbers,U,taylor_eval,zero_add,u]
    push_cast
    rfl
  · rw [numbers,v]
    push_cast
    rfl
  rw [K,v,Int.cast_neg]

theorem inverse_entries {M N c : ℕ → ℚ} (h : Source M N c) (n : ℕ) (i j : Fin n) :
    (table n)⁻¹ i j = if j.val=0 then -c i.val else
      (if j.val-1=i.val then 1 else 0) -
        ((i.val.choose (j.val-1):ℚ)*(-1:ℚ)^(i.val-(j.val-1))*M (i.val-(j.val-1))) := by
  obtain ⟨rfl,rfl,rfl⟩ := identify h
  rw [matrix_inverse]
  change (I i.val).coeff j.val=_
  generalize j.val=l
  cases l with
  | zero => simp [I_zero,K]
  | succ r => simp only [I_next,coefficients appU,Nat.succ_ne_zero,ite_false,
      Nat.add_one_sub_one,mul_assoc,sign_cancel]

end
end Ledin
