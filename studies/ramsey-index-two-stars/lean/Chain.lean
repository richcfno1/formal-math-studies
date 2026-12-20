import Bins
import Layout

/-! Removing the last edge set before recursing enforces pairwise edge-disjointness. -/
namespace Galaxy
open Finset
open scoped Classical
noncomputable section

variable {V : Type}

inductive Chain (side col : V → Bool) : Finset V → ℕ → Finset V → Prop where
  | nil {S} : Chain side col S 0 ∅
  | step {S k E F} :
      F ⊆ S → #F = k+1 → Mono col F → Chain side col (S \ F) k E →
      Embeds side E F → Chain side col S (k+1) F

variable {side col : V → Bool} {S E : Finset V} {k x y a b c d u v : ℕ}

theorem Chain.bound (h : Chain side col S k E) : tri k ≤ #S := by
  induction h with
  | nil => rw [tri_zero]; exact Nat.zero_le _
  | step sub e _ _ _ ih =>
    rw [tri_step]
    have := card_le_card sub
    rw [card_sdiff_of_subset sub] at ih
    omega

def Present (side col : V → Bool) (S : Finset V) (k x y : ℕ) :=
  ∃ E, Chain side col S k E ∧ Shape side E x y

def Built (side col : V → Bool) (k x y a b c d : ℕ) :=
  ∀ S, Counts side col S a b c d → Present side col S k x y

theorem start (side col : V → Bool) (a b c d : ℕ) : Built side col 0 0 0 a b c d := by
  intro S _
  exact ⟨∅,.nil,false,by simp [piece],by simp [piece]⟩

theorem next {F : Finset V} (sub : F ⊆ S) (m : Mono col F) (q : Shape side F u v)
    (i : x ≤ u) (j : y ≤ v) (e : u+v = k+1) (p : Present side col (S \ F) k x y) :
    Present side col S (k+1) u v := by
  obtain ⟨E,r,s⟩ := p
  exact ⟨F,.step sub (q.size.trans e) m r (s.embeds q i j),q⟩

theorem Layout.built (side col : V → Bool) (p : Layout k x y a b c d) :
    Built side col k x y a b c d := by
  induction p with
  | zero => exact start side col _ _ _ _
  | @AB k x y a b c d u v _ m n e ih =>
    rintro S ⟨r,s,t,w⟩
    obtain ⟨F,sub,mono,shape,q⟩ := choose_layer false false (side := side) (col := col) (S := S)
      (u := u) (v := v) (by rw [r]; omega) (by rw [Bool.not_false,s]; omega)
    apply next sub mono shape m n e
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩
  | @BA k x y a b c d u v _ m n e ih =>
    rintro S ⟨r,s,t,w⟩
    obtain ⟨F,sub,mono,shape,q⟩ := choose_layer false true (side := side) (col := col) (S := S)
      (u := u) (v := v) (by rw [s]; omega) (by rw [Bool.not_true,r]; omega)
    apply next sub mono shape m n e
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩
  | @CD k x y a b c d u v _ m n e ih =>
    rintro S ⟨r,s,t,w⟩
    obtain ⟨F,sub,mono,shape,q⟩ := choose_layer true false (side := side) (col := col) (S := S)
      (u := u) (v := v) (by rw [t]; omega) (by rw [Bool.not_false,w]; omega)
    apply next sub mono shape m n e
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩
  | @DC k x y a b c d u v _ m n e ih =>
    rintro S ⟨r,s,t,w⟩
    obtain ⟨F,sub,mono,shape,q⟩ := choose_layer true true (side := side) (col := col) (S := S)
      (u := u) (v := v) (by rw [w]; omega) (by rw [Bool.not_true,t]; omega)
    apply next sub mono shape m n e
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩

theorem Fits.realize (h : Fits k a b c d) (q : Counts side col S a b c d) :
    ∃ E, Chain side col S k E := by
  obtain ⟨_,_,p⟩ := h
  obtain ⟨E,r,_⟩ := p.built side col S q
  exact ⟨_,r⟩

end
end Galaxy
