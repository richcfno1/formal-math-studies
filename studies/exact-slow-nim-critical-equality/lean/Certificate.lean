import Drops

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

inductive Tree where
  | leaf
  | node (l : Tree) (z replies : ℕ) (r : Tree)

def contains (k : ℕ) : Tree → Bool
  | .leaf => false
  | .node l z _ r =>
    if k<z then contains k l else if z<k then contains k r else true

def verify (P : ℕ → ℕ → Bool) : Tree → Bool
  | .leaf => true
  | .node l z rs r => P z rs && verify P l && verify P r

def validReply (t : Tree) (m z u : ℕ) :=
  legalKey z u && contains (crop (target z u) (m+1)) t

def checkReplies (t : Tree) (m : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | z::zs, rs => validReply t m z (rs%16^12) && checkReplies t m zs (rs/16^12)

def checkEntry (t : Tree) (z u : ℕ) :=
  if u=0 then contains (crop z 9) t else validReply t 8 z u

def checkStarts (t : Tree) : List ℕ → ℕ → Bool
  | [], _ => true
  | z::zs,rs => checkEntry t z (rs%16^12) && checkStarts t zs (rs/16^12)

def Valid (m : ℕ) (t : Tree) : Prop :=
  ∀ X : H, contains (code X) t=true → (∀ i, X i ≤ m+1) →
    R 9 X%2=0 ∧ R 9 X≤m

variable {t s : Tree} {m z u rs : ℕ} {X : H} {zs : List ℕ}

theorem access {P : ℕ → ℕ → Bool} (good : verify P s=true) (h : contains z s=true) :
    ∃ rs, P z rs=true := by
  induction s with
  | leaf => simp [contains] at h
  | node l k replies r ihl ihr =>
    simp only [verify,Bool.and_eq_true] at good
    rw [contains] at h
    split at h
    · exact ihl good.1.2 h
    split at h
    · exact ihr good.2 h
    have f : z=k := by omega
    exact f.symm ▸ Exists.intro replies good.1.1

theorem Valid.cropped (v : Valid m t) (e : contains (crop (code X) (m+1)) t=true) :
    R 9 X%2=0 ∧ R 9 X≤m := by
  rw [crop_code] at e
  have u := v _ e (fun _ => min_le_right _ _)
  rw [preserve 9 (trim X (m+1)) X (by
    intro i
    unfold trim at u ⊢
    by_cases h : X i≤m+1
    · exact .inl (min_eq_left h)
    rw [min_eq_right (by omega)]
    right
    omega)]
  exact u

theorem Valid.reply (v : Valid m t) (e : validReply t m (code X) u=true) :
    R 9 X%2=1 ∧ R 9 X ≤ m+1 := by
  rw [validReply,Bool.and_eq_true] at e
  obtain ⟨S,h,g⟩ := key_legal e.1
  rw [g] at e
  have p := v.cropped e.2
  exact ⟨(even_child h p.1).1,(even_child h p.1).2.trans (Nat.succ_le_succ p.2)⟩

theorem extract_reply (h : checkReplies t m zs rs=true) (e : z∈zs) :
    ∃ u, validReply t m z u=true := by
  induction zs generalizing rs with
  | nil => simp at e
  | cons a l ih =>
    rw [checkReplies,Bool.and_eq_true] at h
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,h.1⟩
    exact ih h.2 e

def baseTest (z _rs : ℕ) := (firsts z).isEmpty
def rowTest (t : Tree) (m z rs : ℕ) := checkReplies t m (firsts z) rs

theorem base_valid (g : verify baseTest s=true) : Valid 0 s := by
  intro X e h
  obtain ⟨_,f⟩ := access g e
  have no : firsts (code X) = [] := List.isEmpty_iff.mp f
  apply all_odd
  intro S u
  have := first_complete u (fun i => (h i).trans (by decide))
  rw [no] at this
  exact False.elim (List.not_mem_nil this)

theorem step_valid (v : Valid m t) (b : m≤8) (g : verify (rowTest t m) s=true) :
    Valid (m+2) s := by
  intro X e h
  obtain ⟨_,f⟩ := access g e
  apply all_odd
  intro S u
  obtain ⟨_,r⟩ := extract_reply f (first_complete u (fun i => (h i).trans (by omega)))
  have p := v.reply r
  exact ⟨p.1,Nat.lt_succ_of_le p.2⟩

theorem extract_entry (h : checkStarts t zs rs=true) (e : z∈zs) :
    ∃ u, checkEntry t z u=true := by
  induction zs generalizing rs with
  | nil => simp at e
  | cons a l ih =>
    rw [checkStarts,Bool.and_eq_true] at h
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,h.1⟩
    exact ih h.2 e

theorem exclude (v : Valid 8 t) (g : checkStarts t starts rs=true) (h : X<witness) :
    R 9 X ≠ 10 := by
  intro a
  have u := weight_lower 9 X
  rw [a] at u
  obtain ⟨_,p⟩ := extract_entry g (starts_complete h u)
  unfold checkEntry at p
  split at p
  · have t := v.cropped p
    omega
  have t := v.reply p
  omega

end
end Critical
