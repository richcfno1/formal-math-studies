import LiftCaps

namespace FixedParts

open Finset List

def bounded (n k q : ℕ) : ℕ := W (replicate n q) k

/-- Difference at the positive maximum q+1. -/
def exactAt (n k q : ℕ) : ℕ := bounded n k (q+1) - bounded n k q

def caps (n q i : ℕ) : List ℕ :=
  replicate i (q+1) ++ replicate (n-1-i) q

def term (n k q i : ℕ) : ℕ := W (caps n q i) ((k:ℤ)-q-1)

theorem telescoping (n k q i : ℕ) (hi : i ≤ n) :
    W (replicate i (q+1) ++ replicate (n-i) q) k =
      bounded n k q + ∑ j ∈ Finset.range i, term n k q j := by
  induction i with
  | zero => simp [bounded]
  | succ i ih =>
    have h := ih (by omega)
    rw [show n-i=n-1-i+1 by omega, replicate_succ, front] at h
    rw [replicate_succ, cons_append, show n-(i+1)=n-1-i by omega, raise_cap,
      h, Finset.sum_range_succ, Nat.add_assoc]
    unfold term caps
    rw [show (k:ℤ)-1-q=k-q-1 by omega]

theorem split_maximum (n k q : ℕ) :
    exactAt n k q = ∑ i ∈ Finset.range n, term n k q i := by
  have h := telescoping n k q n le_rfl
  simp only [Nat.sub_self, replicate_zero,append_nil] at h
  change bounded n k (q+1) = _ at h
  rw [exactAt,h,Nat.add_sub_cancel_left]

theorem caps_step (n q i : ℕ) :
    caps n (q+1) i = (caps n q i).map Nat.succ := by
  simp [caps]

theorem separated {A B : List ℕ} {q : ℕ} (h : A.length = B.length)
    (ha : ∀ a ∈ A, a ≤ q) (hb : ∀ b ∈ B, q ≤ b) : Bounds A B := by
  induction A generalizing B with
  | nil =>
    have : B=[] := by simpa using h.symm
    subst B
    exact List.Forall₂.nil
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      apply List.Forall₂.cons ((ha _ (by simp : a ∈ a::A)).trans (hb _ (by simp : b ∈ b::B)))
      exact ih (by simpa using h) (fun u hu => ha u (by simp [hu]))
        (fun v hv => hb v (by simp [hv]))

theorem caps_ordered {n q r i j : ℕ} (hi : i < n) (hj : j < n) (hqr : q < r) :
    Bounds (caps n q i) (caps n r j) := by
  apply separated (q:=q+1)
  · simp [caps]; omega
  · intro a ha
    simp [caps,List.mem_replicate] at ha
    omega
  · intro b hb
    simp [caps,List.mem_replicate] at hb
    omega

theorem term_compare {n q r i j : ℕ} (k : ℕ) (hi : i < n) (hj : j < n) (hqr : q < r) :
    term n k q i * term n k (r+1) j ≤ term n k (q+1) i * term n k r j := by
  unfold term
  rw [caps_step n r, caps_step n q, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      show (k:ℤ)-(r+1)-1=k-r-1-1 by omega, show (k:ℤ)-(q+1)-1=k-q-1-1 by omega]
  exact lift_step (caps_ordered hi hj hqr) (by omega)

theorem strong (n k : ℕ) {q r : ℕ} (hqr : q ≤ r) :
    exactAt n k q * exactAt n k (r+1) ≤ exactAt n k (q+1) * exactAt n k r := by
  rcases hqr.eq_or_lt with he | ht
  · rw [he, Nat.mul_comm]
  simp only [split_maximum]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_sum,mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact term_compare k (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ht

theorem log_concave (n k q : ℕ) :
    exactAt n k q * exactAt n k (q+2) ≤ exactAt n k (q+1)^2 := by
  rw [sq]
  exact strong n k (Nat.le_succ _)

theorem beyond {n k q : ℕ} (h : k ≤ q) : exactAt n k q = 0 := by
  rw [split_maximum]
  apply Finset.sum_eq_zero
  intro i _
  exact counts_neg (by omega) _

end FixedParts
