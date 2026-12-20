import Capacity
import Chain

/-! The minimum over colorings of the maximum length of an ascending
Ramsey chain. No restriction to one-star layers is made. -/
namespace Galaxy
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {side col : V → Bool} {S : Finset V} {k : ℕ}

def available (side col : V → Bool) (S : Finset V) (k : ℕ) := ∃ E, Chain side col S k E

def ARc (side col : V → Bool) (S : Finset V) :=
  Nat.findGreatest (available side col S) S.card

theorem available.ar (a : available side col S k) : k ≤ ARc side col S := by
  have h := a
  obtain ⟨E,q⟩ := h
  have r := q.bound
  have l := tri_mono.id_le k
  exact Nat.le_findGreatest (l.trans r) a

theorem maximum (side col : V → Bool) (S : Finset V) : available side col S (ARc side col S) :=
  Nat.findGreatest_spec (Nat.zero_le _) (show available side col S 0 from ⟨∅,.nil⟩)

theorem attained (side : V → Bool) (S : Finset V) :
    ∃ n : ℕ, ∃ col : V → Bool, ARc side col S = n :=
  ⟨_,fun _ => false,rfl⟩

def AR (side : V → Bool) (S : Finset V) := Nat.find (attained side S)

theorem minimum (side : V → Bool) (S : Finset V) : ∃ col, ARc side col S = AR side S :=
  Nat.find_spec (attained side S)

theorem worst (side col : V → Bool) (S : Finset V) : AR side S ≤ ARc side col S :=
  Nat.find_min' (attained side S) ⟨col,rfl⟩

theorem ceiling (side col : V → Bool) (n : #S < tri (k+1)) : ARc side col S ≤ k := by
  obtain ⟨_,h⟩ := maximum side col S
  exact Nat.lt_succ_iff.mp (tri_mono.lt_iff_lt.mp (h.bound.trans_lt n))

theorem colored (side col : V → Bool) (m : 4 ≤ k)
    (lo : tri k ≤ #S) (hi : #S < tri (k+1)) :
    ARc side col S ≤ k ∧
    (tri k < #S → ARc side col S = k) ∧
    (ARc side col S = k-1 ∨ ARc side col S = k) := by
  have q := ceiling side col hi
  let a := #(bin side col S false false)
  let b := #(bin side col S false true)
  let c := #(bin side col S true false)
  let d := #(bin side col S true true)
  have p : Counts side col S a b c d := ⟨rfl,rfl,rfl,rfl⟩
  have r := p.size
  have l : k-1 ≤ ARc side col S := by
    have e : tri (k-1) + k = tri k := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (tri_step (k-1)).symm
    have f : Pure (k-1) a b c d := three_spare (by omega)
    exact available.ar (f.fits.realize p)
  exact ⟨q,fun h => q.antisymm (available.ar ((fit m (h.trans_eq r)).realize p)),by omega⟩

theorem ramsey (side : V → Bool) (m : 4 ≤ k) (lo : tri k ≤ #S) (hi : #S < tri (k+1)) :
    (tri k < #S → AR side S = k) ∧
    (#S = tri k → AR side S = k-1 ∨ AR side S = k) := by
  obtain ⟨col,q⟩ := minimum side S
  rw [← q]
  exact ⟨(colored side col m lo hi).2.1,fun _ => (colored side col m lo hi).2.2⟩

def Two (side : V → Bool) (S : Finset V) := ∀ p, (piece side S p).Nonempty

def Conjecture41 :=
  ∀ (V : Type) (side : V → Bool) (S : Finset V), Two side S →
    ∀ k : ℕ, 4 ≤ k → (k+1).choose 2 ≤ #S → #S < (k+2).choose 2 →
      ((k+1).choose 2 < #S → AR side S = k) ∧
      (#S = (k+1).choose 2 → AR side S = k-1 ∨ AR side S = k)

theorem main : Conjecture41 := fun _ side _ _ _ m lo hi => ramsey side m lo hi

end
end Galaxy
