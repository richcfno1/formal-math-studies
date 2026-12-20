import Rows
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

/- A tuple is stored as l flattened partitions. Label t+1 has token 2t.
A block with minimum t+1 ends with the marker 2t+1.
Blocks are ordered by increasing minima. -/
abbrev Tuple (l : ℕ) := Fin l → List ℕ

def cut (n : ℕ) (P : Tuple l) : Tuple l :=
  fun i => (P i).filter (fun x => decide (x < 2*n))

def appendLeader (n : ℕ) (P : Tuple l) : Tuple l :=
  fun i => P i ++ [2*n,2*n+1]

def insertMember (n : ℕ) (P : Tuple l) (f : Fin l → ℕ) : Tuple l :=
  fun i => (P i).insertIdx (f i) (2*n)

/-- Simultaneous restrictions to the first t and t+1 labels.
Only a new common leader is permitted while t < r. -/
def Stage (r t : ℕ) (P : Tuple l) : Prop :=
  cut (t+1) P = appendLeader t (cut t P) ∨
   (r ≤ t ∧ ∃ f : Fin l → ℕ, (∀ i, f i < (cut t P i).length) ∧
     cut (t+1) P = insertMember t (cut t P) f)

structure Legal (r n k : ℕ) (P : Tuple l) : Prop where
  full : cut n P = P
  len : ∀ i, (P i).length = n+k
  steps : ∀ t < n, Stage r t P

abbrev Family (l r n k : ℕ) := {P : Tuple l // Legal r n k P}

def number (l r n k : ℕ) := Nat.card (Family l r n k)

variable {l r k t : ℕ} {P Q : Tuple l} {f g : Fin l → ℕ}

theorem cut_zero (P : Tuple l) : cut 0 P = fun _ => [] := by
  funext i
  exact List.filter_eq_nil_iff.mpr (by simp)

theorem cut_cut (P : Tuple l) (h : t ≤ n) : cut t (cut n P) = cut t P := by
  funext i
  rw [cut,cut,List.filter_filter,cut]
  apply congrArg (fun p => List.filter p (P i))
  funext x
  simp
  omega

theorem bounded_iff : cut n P = P ↔ ∀ i, ∀ x ∈ P i, x < 2*n := by
  rw [funext_iff]
  simp [cut,List.filter_eq_self]

theorem stage_restrict (P : Tuple l) (h : t < n) : Stage r t (cut n P) ↔ Stage r t P := by
  rw [Stage,cut_cut _ h,cut_cut _ h.le,Stage]

theorem filter_insert {L : List ℕ} {x j : ℕ} {b : ℕ → Bool} (hx : b x = false) :
    (L.insertIdx j x).filter b = L.filter b := by
  induction L generalizing j with
  | nil => cases j <;> simp [hx]
  | cons a L ih =>
    cases j with
    | zero => simp [hx]
    | succ j => simp [List.filter_cons,ih]

theorem cut_append (h : cut n P = P) : cut n (appendLeader n P) = P := by
  funext i
  have he := congrFun h i
  simpa [cut,appendLeader] using he

theorem cut_insert (h : cut n P = P) (f : Fin l → ℕ) :
    cut n (insertMember n P f) = P := by
  funext i
  rw [cut,insertMember,filter_insert (by simp)]
  exact congrFun h i

theorem full_append (h : cut n P = P) : cut (n+1) (appendLeader n P) = appendLeader n P := by
  rw [bounded_iff] at h ⊢
  intro i x hx
  simp [appendLeader] at hx
  rcases hx with hx|hx|hx
  · have := h i x hx
    omega
  all_goals omega

theorem full_insert (h : cut n P = P) (hf : ∀ i, f i < (P i).length) :
    cut (n+1) (insertMember n P f) = insertMember n P f := by
  rw [bounded_iff] at h ⊢
  intro i x hx
  rcases (List.mem_insertIdx (hf i).le).mp hx with hx | hx
  · omega
  have := h i x hx
  omega

theorem Legal.append (h : Legal r n k P) : Legal r (n+1) (k+1) (appendLeader n P) := by
  refine ⟨full_append h.full,fun i => ?_,fun t ht => ?_⟩
  · simp [appendLeader,h.len];omega
  rcases (show t ≤ n by omega).eq_or_lt with rfl|hl
  · left
    rw [full_append h.full,cut_append h.full]
  exact (stage_restrict _ hl).mp (by rw [cut_append h.full];exact h.steps _ hl)

theorem Legal.insert (h : Legal r n k P) (hr : r ≤ n) (hf : ∀ i, f i < (P i).length) :
    Legal r (n+1) k (insertMember n P f) := by
  refine ⟨full_insert h.full hf,fun i => ?_,fun t ht => ?_⟩
  · rw [insertMember,List.length_insertIdx,ite_eq_left (hf i).le,h.len]
    omega
  rcases (show t ≤ n by omega).eq_or_lt with rfl|hl
  · right
    rw [full_insert h.full hf,cut_insert h.full]
    exact ⟨hr,f,hf,rfl⟩
  exact (stage_restrict _ hl).mp (by rw [cut_insert h.full];exact h.steps _ hl)

end Lah
