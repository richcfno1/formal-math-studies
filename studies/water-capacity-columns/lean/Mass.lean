import Words

namespace Water
open Finset
open scoped Classical
noncomputable section
variable {n m N : ℕ}

def mass (w : Weight n m) (p : Word n m → Prop) := ∑ f, if p f then w f else 0

theorem mass_eq {w : Weight n m} {p q : Word n m → Prop} (a : Exchangeable w)
    (σ : Equiv.Perm (Fin n)) (h : ∀ f, p f ↔ q (f ∘ σ)) : mass w p = mass w q := by
  apply Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin m)))
  intro f
  change (if p f then w f else 0) = (if q (f ∘ σ) then w (f ∘ σ) else 0)
  simp [h f,a σ f]

theorem mass_nonneg {w : Weight n m} (a : ∀ f, 0 ≤ w f) (p : Word n m → Prop) :
    0 ≤ mass w p := by
  apply sum_nonneg
  intro f _
  split
  · exact a f
  · exact le_rfl

theorem mass_pos {w : Weight n m} (a : ∀ f, 0 < w f) {p : Word n m → Prop}
    (h : ∃ f, p f) : 0 < mass w p := by
  apply sum_pos'
  · intro f _
    split
    · exact (a f).le
    · exact le_rfl
  obtain ⟨f,q⟩ := h
  exact ⟨f,mem_univ _,by simpa [q] using a f⟩

def dryL (i : Fin n) (d : ℕ) (f : Word n m) := ∀ j < i, ¬high f i d j
def dryR (i : Fin n) (d : ℕ) (f : Word n m) := ∀ j > i, ¬high f i d j
def dry (i : Fin n) (d : ℕ) (f : Word n m) := ∀ j, j ≠ i → ¬high f i d j

theorem dry_iff (i : Fin n) (d : ℕ) (f : Word n m) :
    dry i d f ↔ dryL i d f ∧ dryR i d f := by
  unfold dry dryL dryR
  exact ⟨fun a => ⟨fun j h => a j h.ne,fun j h => a j h.ne'⟩,
    fun a j h => (lt_or_gt_of_ne h).elim (a.1 j) (a.2 j)⟩

theorem inclusion (w : Weight n m) (i : Fin n) {d : ℕ} (h : 0 < d) :
    tail w d i = (∑ f, w f) + mass w (dry i d) - mass w (dryL i d) - mass w (dryR i d) := by
  unfold tail atCol
  simp only [i.isLt, ↓reduceDIte,Fin.eta]
  unfold mass
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  have e : d ≤ depth f i ↔ ¬dryL i d f ∧ ¬dryR i d f := by
    simp [depth_iff f i h,dryL,dryR]
  by_cases a : dryL i d f <;> by_cases b : dryR i d f <;>
    simp [dry_iff,e,a,b]

def pattern (d r k : ℕ) (f : Word (N+1) m) :=
  (∀ j : Fin (N+1), j.val < r → ¬high f (Fin.last N) d j) ∧
  (∀ j : Fin (N+1), j.val < N → N ≤ j.val + k → high f (Fin.last N) d j)

def A (w : Weight (N+1) m) (d r k : ℕ) := mass w (pattern d r k)

theorem pattern_zero (f : Word (N+1) m) (d r : ℕ) :
    pattern d r 0 f ↔ ∀ j : Fin (N+1), j.val < r → ¬high f (Fin.last N) d j := by
  exact ⟨And.left,fun a => ⟨a,fun j h k => (Nat.not_le_of_gt h k).elim⟩⟩

end
end Water
