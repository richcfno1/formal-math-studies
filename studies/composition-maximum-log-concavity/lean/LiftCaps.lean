import Compare

namespace FixedParts

theorem ratios {a b c d e f : ℕ} (p : a*d ≤ c*b) (q : c*f ≤ e*d) (h : a ≤ c) :
    a*f ≤ e*b := by
  by_cases hc : c = 0
  · simp [show a=0 by omega]
  by_cases hd : d = 0
  · rw [hd,mul_zero] at q
    have hf : f = 0 := by
      have z := Nat.eq_zero_of_le_zero q
      exact (Nat.mul_eq_zero.mp z).resolve_left hc
    simp [hf]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
  calc
    _ = a*d*f := by ring
    _ ≤ c*b*f := Nat.mul_le_mul_right _ p
    _ = c*f*b := by ring
    _ ≤ e*d*b := Nat.mul_le_mul_right _ q
    _ = _ := by ring

theorem join {A B C D : List ℕ} (h : Bounds A B) (h' : Bounds C D) :
    Bounds (A ++ C) (B ++ D) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem front (A C : List ℕ) (u : ℕ) (x : ℤ) :
    W (A ++ u::C) x = W (u::(A ++ C)) x :=
  (counts_perm (List.perm_cons_append_cons _ (List.Perm.refl _)) x).symm

theorem partial_lift {A B C D : List ℕ} (h : Bounds A B) (h' : Bounds C D)
    {x y : ℤ} (hxy : y ≤ x) :
    W (A ++ C) x * W (B.map Nat.succ ++ D) y ≤
      W (A.map Nat.succ ++ C) x * W (B ++ D) y := by
  induction h generalizing C D with
  | nil => exact le_rfl
  | @cons u v A B hu h ih =>
    have p := compare_raise (join h h') hu hxy
    have q := ih (List.Forall₂.cons (Nat.succ_le_succ hu) h')
    rw [front, front, front, front] at q
    have m := counts_mono (List.Forall₂.cons (Nat.le_succ u)
      (show Bounds (A++C) (A++C) by
        generalize A++C = L
        induction L with
        | nil => exact List.Forall₂.nil
        | cons a A i => exact List.Forall₂.cons le_rfl i)) x
    exact ratios p q m

theorem all_lift {A B : List ℕ} (h : Bounds A B) {x y : ℤ} (hxy : y ≤ x) :
    W A x * W (B.map Nat.succ) y ≤ W (A.map Nat.succ) x * W B y := by
  simpa using partial_lift h List.Forall₂.nil hxy

theorem lift_self (A : List ℕ) : Bounds A (A.map Nat.succ) := by
  induction A with
  | nil => exact List.Forall₂.nil
  | cons a A ih => exact List.Forall₂.cons (Nat.le_succ a) ih

theorem lift_compare {A B : List ℕ} (h : Bounds A B) :
    Bounds (A.map Nat.succ) (B.map Nat.succ) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hu _ ih => exact List.Forall₂.cons (Nat.succ_le_succ hu) ih

/-- Increase every cap, and lower the residual sum by one. -/
theorem lift_step {A B : List ℕ} (h : Bounds A B) {x y : ℤ} (hxy : y ≤ x) :
    W A x * W (B.map Nat.succ) (y-1) ≤ W (A.map Nat.succ) (x-1) * W B y := by
  have p := all_lift h hxy
  have q := compare_counts (lift_compare h) (x-1) (y-1) 1 (by omega) (by omega)
  rw [sub_add_cancel, sub_add_cancel] at q
  exact ratios p q (counts_mono (lift_self _) _)

end FixedParts
