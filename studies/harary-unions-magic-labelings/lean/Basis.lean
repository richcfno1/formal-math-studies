import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

namespace Magic

abbrev Vertex (t : ℕ) := Fin t × Fin 4
abbrev Edge (t : ℕ) := Fin t × Fin 6

def star : Fin 4 → Fin 3 → Fin 6 := ![![0,2,4],![0,3,5],![1,2,5],![1,3,4]]

def incident {t : ℕ} (v : Vertex t) (e : Edge t) :=
  v.1=e.1 ∧ ∃ i, star v.2 i=e.2

def value {t : ℕ} (V : Vertex t → ℕ) (E : Edge t → ℕ) (v : Vertex t) :=
  V v + ∑ i, E (v.1,star v.2 i)

def interval {α : Type} (f : α → ℕ) (lo size : ℕ) :=
  ∀ n, (∃ a, f a=n) ↔ lo < n ∧ n ≤ lo+size

def Total {t : ℕ} (V : Vertex t → ℕ) (E : Edge t → ℕ) (c : ℕ) :=
  Function.Injective (Sum.elim V E) ∧ interval (Sum.elim V E) 0 (10*t) ∧
  ∀ v, value V E v=c

def ESuper (t c : ℕ) := ∃ V E, Total (t:=t) V E c ∧ interval E 0 (6*t)

def VSuper (t c : ℕ) := ∃ V E, Total (t:=t) V E c ∧ interval V 0 (4*t)

def Conjecture2 := ∀ t : ℕ, 1 < t → ∃ c, ESuper t c

def OddCopies := ∀ t : ℕ, 1 < t → t%2=1 → ∃ c, VSuper t c

theorem noRepeats : ∀ v i j, star v i=star v j → i=j := by decide +kernel

theorem endpoints {t : ℕ} (e : Edge t) :
    ∃ u v, u ≠ v ∧ ∀ w, incident w e ↔ w=u ∨ w=v := by
  have H : ∀ j : Fin 6, ∃ a b : Fin 4, a ≠ b ∧ ∀ i, (∃ r, star i r=j) ↔ i=a ∨ i=b := by
    decide +kernel
  obtain ⟨a,b,n,p⟩ := H e.2
  exact ⟨(e.1,a),(e.1,b),fun h => n (congrArg Prod.snd h),fun w => by
    simp [incident,p,Prod.ext_iff,and_or_left]⟩

theorem completeCopies {t : ℕ} (u v : Vertex t) (n : u ≠ v) :
    (∃ e, incident u e ∧ incident v e) ↔ u.1=v.1 := by
  constructor
  · rintro ⟨e,a,b⟩
    exact a.1.trans b.1.symm
  intro l
  have H : ∀ i j, i ≠ j → ∃ r s, star i r=star j s := by decide +kernel
  obtain ⟨r,s,h⟩ := H u.2 v.2 (fun q => n (Prod.ext l q))
  exact ⟨(u.1,star u.2 r),⟨rfl,r,rfl⟩,l.symm,s,h.symm⟩

theorem simple {t : ℕ} (u v : Vertex t) (n : u ≠ v) (a b : Edge t)
    (h : incident u a) (g : incident u b) (x : incident v a) (y : incident v b) : a=b := by
  have H : ∀ i j r s m l, i ≠ j → star i r=star j m → star i s=star j l →
      star i r=star i s := by decide +kernel
  obtain ⟨ha,r,hr⟩ := h
  obtain ⟨ga,s,hs⟩ := g
  obtain ⟨xa,m,hm⟩ := x
  obtain ⟨_,l,hl⟩ := y
  have ne : u.2 ≠ v.2 := fun q => n (Prod.ext (ha.trans xa.symm) q)
  exact Prod.ext (ha.symm.trans ga)
    (hr.symm.trans ((H _ _ r s m l ne (hr.trans hm.symm) (hs.trans hl.symm)).trans hs))

end Magic
