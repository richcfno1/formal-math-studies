import Build

open Finset
namespace Canyon


def across (w : Cell) := w.2.1
def along (w : Cell) := w.2.2
def AtLeast (P : Shape) (f : Cell → ℤ) (i a : ℕ) : Prop :=
  ∃ w ∈ P, f w = i ∧ (a:ℤ) ≤ w.1

def profile (P : Shape) (f : Cell → ℤ) (m : ℕ) :=
  List.ofFn fun i : Fin m =>
    (P.filter fun w => f w = (i.val:ℤ)).sup fun w => w.1.toNat+1

theorem vertical {P : Shape} (h : Poly P) {w : Cell} (g : w ∈ P) : 0 ≤ w.1 := by
  have := h.2.1 _ g
  omega

theorem profile_iff {P : Shape} (h : Poly P) (f : Cell → ℤ) (m : ℕ)
    (g : ∀ w ∈ P, f w < m) (i a : ℕ) :
    a < ht (profile P f m) i ↔ AtLeast P f i a := by
  by_cases s : i < m
  · simp only [ht,profile,List.getElem?_ofFn,dite_eq_left s,Option.getD_some,
      Finset.lt_sup_iff,mem_filter,AtLeast]
    constructor
    · rintro ⟨w,⟨p,t⟩,k⟩
      exact ⟨w,p,t,by have := vertical h p;omega⟩
    rintro ⟨w,p,t,k⟩
    exact ⟨w,⟨p,t⟩,by omega⟩
  rw [ht_out (by simp [profile];omega)]
  simp only [Nat.not_lt_zero,false_iff]
  rintro ⟨w,p,t,_⟩
  have := g _ p
  omega

theorem profile_pos {P : Shape} (f : Cell → ℤ) {m : ℕ}
    (e : ∀ i < m, ∃ w ∈ P, f w = (i:ℤ)) : pos (profile P f m) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨w,h,g⟩ := e i.val i.isLt
  apply le_trans _ (le_sup (f:=fun w : Cell => w.1.toNat+1) (mem_filter.mpr ⟨h,g⟩))
  omega

theorem row_iff {x y : Line} (g : y ≠ []) (e : peak x = peak y) (i a : ℕ) :
    a < ht x i ↔ AtLeast (build x y) across i a := by
  constructor
  · intro h
    obtain ⟨j,_,u⟩ := ht_peak g
    have w := ht_side x i
    refine ⟨(a,i,j),mem_build.mpr ?_,rfl,by simp⟩
    simp [h,u]
    omega
  rintro ⟨⟨b,c,d⟩,p,r,k⟩
  rw [mem_build] at p
  change c = (i:ℤ) at r
  change (a:ℤ) ≤ b at k
  subst c
  simp only [Int.toNat_natCast] at p
  omega

theorem col_iff {x y : Line} (g : x ≠ []) (e : peak x = peak y) (i a : ℕ) :
    a < ht y i ↔ AtLeast (build x y) along i a := by
  constructor
  · intro h
    obtain ⟨j,_,u⟩ := ht_peak g
    have w := ht_side y i
    refine ⟨(a,j,i),mem_build.mpr ?_,rfl,by simp⟩
    simp [h,u]
    omega
  rintro ⟨⟨b,c,d⟩,p,r,k⟩
  rw [mem_build] at p
  change d = (i:ℤ) at r
  change (a:ℤ) ≤ b at k
  subst d
  simp only [Int.toNat_natCast] at p
  omega

theorem build_injective (v : ℕ) :
    Set.InjOn (fun p : Pair => build p.1 p.2) ↑(rect v) := by
  rintro ⟨x,y⟩ u ⟨z,w⟩ k h
  change build x y = build z w at h
  obtain ⟨p,q,b,d,e,_⟩ := mem_rect.mp u
  obtain ⟨p',q',b',d',e',_⟩ := mem_rect.mp k
  apply Prod.ext
  · apply ht_ext p p'
    intro i
    have r : ∀ a, a < ht x i ↔ a < ht z i := fun a => by
      rw [row_iff d e,row_iff d' e',h]
    have := r (ht x i)
    have := r (ht z i)
    omega
  apply ht_ext q q'
  intro i
  have r : ∀ a, a < ht y i ↔ a < ht w i := fun a => by
    rw [col_iff b e,col_iff b' e',h]
  have := r (ht y i)
  have := r (ht w i)
  omega

end Canyon
