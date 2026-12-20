import Components

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Certified
variable {V : Type} [Fintype V] {G H : SimpleGraph V}
set_option linter.unusedSectionVars false
open Node
variable {t r : ℕ}

variable {D : Finset (Node t r)}

theorem a_leaf {D : Finset V} {w z : V} (l : leaf G w z) (h : dominates G D) :
    1 ≤ bit D z + bit D w := by
  by_cases hw : w ∈ D
  · simp [bit,hw]
  obtain ⟨x,hx,e⟩ := h w hw
  have hz := l.2 _ e ▸ hx
  simp [bit,hw,hz]

theorem short_both (h : certified (family t r) D) (hub : o ∈ D) (i : Fin t) :
    2 ≤ bit D (p i) + bit D (q i) := by
  have hp := leaf_support (atQ i) h
  rcases h.2 _ hp with all | ⟨x,y,n,e,f,nx,ny⟩
  · have hq := all _ (atQ i).1.symm
    simp [bit,hp,hq]
  have xa : x = q i := ((atP i).2.2.2 _ e).resolve_left fun e => nx (e.symm ▸ hub)
  have ya : y = q i := ((atP i).2.2.2 _ f).resolve_left fun e => ny (e.symm ▸ hub)
  exact (n (xa.trans ya.symm)).elim

theorem long_pair (h : dominates (family t r) D) (hub : o ∉ D) (j : Fin r) :
    1 ≤ bit D (a j) + bit D (b j) := by
  by_cases am : a j ∈ D
  · simp [bit,am]
  obtain ⟨x,hx,e⟩ := h _ am
  have bx := ((atA j).2.2.2 _ e).resolve_left fun eq => hub (eq ▸ hx)
  have bm : b j ∈ D := bx ▸ hx
  simp [bit,bm]

theorem count_lower {i j : ℕ}
    (S : ∀ x, i ≤ bit D (p x) + bit D (q x))
    (L : ∀ y, j ≤ bit D (a y) + bit D (b y) + bit D (s y) + bit D (u y) + bit D (v y)) :
    bit D o + t*i + r*j ≤ #D := by
  have sl := sum_le_sum (s := univ) fun x _ => S x
  have ll := sum_le_sum (s := univ) fun y _ => L y
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sl ll
  rw [size_split]
  exact Nat.add_le_add (Nat.add_le_add_left sl _) ll

theorem no_hub (h : dominates (family t r) D) (hub : o ∉ D) : t+2*r ≤ #D := by
  have aux := count_lower (i := 1) (j := 2) (fun x => a_leaf (atQ x) h)
    (fun y => by have := long_pair h hub y; have := a_leaf (atU y) h; omega)
  omega

theorem dom_lower (hr : 1 ≤ r) (h : dominates (family t r) D) : t+r+1 ≤ #D := by
  by_cases hub : o ∈ D
  · have aux := count_lower (i := 1) (j := 1) (fun x => a_leaf (atQ x) h)
      (fun y => by have := a_leaf (atU y) h; omega)
    rw [show bit D o = 1 by simp [bit,hub]] at aux
    omega
  have := no_hub h hub
  omega

theorem cert_lower (h : certified (family t r) D) : min (t+2*r) (1+2*t+r) ≤ #D := by
  by_cases hub : o ∈ D
  · have aux := count_lower (i := 2) (j := 1) (short_both h hub)
      (fun y => by have := a_leaf (atU y) h.1; omega)
    rw [show bit D o = 1 by simp [bit,hub]] at aux
    omega
  have := no_hub h.1 hub
  omega
end Certified
