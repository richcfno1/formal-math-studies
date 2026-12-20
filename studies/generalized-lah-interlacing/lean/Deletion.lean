import Partitions
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

variable {l r k t : ℕ} {P Q : Tuple l} {f g : Fin l → ℕ}

theorem Legal.restrict (h : Legal r n k P) (ht : t ≤ n)
    (hQ : ∀ i, (cut t P i).length = t+j) : Legal r t j (cut t P) :=
  ⟨cut_cut _ le_rfl,hQ,fun _ hi => (stage_restrict _ hi).mpr (h.steps _ (hi.trans_le ht))⟩

theorem Legal.minLen (h : Legal r n k P) (ht : t ≤ n) (i : Fin l) :
    t + min t r ≤ (cut t P i).length := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := ih (by omega)
    rcases h.steps t ht with he | ⟨hr',f,hf,he⟩
    · rw [he,appendLeader,List.length_append]
      simp only [List.length_cons,List.length_nil]
      omega
    rw [he,insertMember,List.length_insertIdx,ite_eq_left (hf i).le]
    omega

theorem Legal.zero_impossible (h : Legal r (n+1) 0 P) (hl : 0 < l) (hr : 0 < r) : False := by
  let i : Fin l := ⟨0,hl⟩
  have hh := h.minLen le_rfl i
  rw [h.full,h.len] at hh
  omega

theorem zero_blocks (hl : 0 < l) (hr : 0 < r) (n : ℕ) : number l r (n+1) 0 = 0 := by
  have : IsEmpty (Family l r (n+1) 0) := ⟨fun P => P.2.zero_impossible hl hr⟩
  simp [number]

def singles (l : ℕ) : ℕ → Tuple l
| 0 => fun _ => []
| n+1 => appendLeader n (singles l n)

theorem singles_legal (l r n : ℕ) : Legal r n n (singles l n) := by
  induction n with
  | zero => exact ⟨cut_zero _,fun _ => rfl,by intros;omega⟩
  | succ n ih => exact ih.append

theorem Legal.start (h : Legal r n k P) (hn : n ≤ r) : P = singles l n := by
  have aux (t : ℕ) (ht : t ≤ n) : cut t P = singles l t := by
    induction t with
    | zero => exact cut_zero _
    | succ t ih =>
      rcases h.steps t ht with he|⟨hr,_⟩
      · rw [he,ih (by omega),singles]
      omega
  simpa [h.full] using aux n le_rfl

theorem initial (hl : 0 < l) (r k : ℕ) : number l r r k = if k=r then 1 else 0 := by
  by_cases he : k=r
  · subst k
    rw [ite_eq_left rfl,number,Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun P Q => Subtype.ext ((P.2.start le_rfl).trans (Q.2.start le_rfl).symm)⟩,
      ⟨⟨_,singles_legal l r r⟩⟩⟩
  have : IsEmpty (Family l r r k) := by
    constructor
    intro P
    let i : Fin l := ⟨0,hl⟩
    have hh := P.2.len i
    rw [P.2.start le_rfl,(singles_legal l r r).len] at hh
    omega
  simp [number,he]

theorem inserted_le {L : List ℕ} {x : ℕ} (hx : x ∉ L) (hi : i < L.length)
    (he : L.insertIdx i x = L.insertIdx j x) : j ≤ i := by
  by_contra! h
  have h' : i < (L.insertIdx i x).length := by
    rw [List.length_insertIdx,ite_eq_left hi.le]
    omega
  have he' := List.getElem_insertIdx_self h'
  simp only [he,List.getElem_insertIdx_of_lt h] at he'
  exact hx (he' ▸ List.getElem_mem (l:=L) hi)

theorem insert_unique (h : cut n P = P) (hf : ∀ i, f i < (P i).length)
    (hg : ∀ i, g i < (P i).length) (he : insertMember n P f = insertMember n P g) : f=g := by
  funext i
  have hx : 2*n ∉ P i := fun hh => lt_irrefl _ (bounded_iff.mp h _ _ hh)
  exact le_antisymm (inserted_le hx (hg i) (congrFun he.symm i))
    (inserted_le hx (hf i) (congrFun he i))

end Lah
