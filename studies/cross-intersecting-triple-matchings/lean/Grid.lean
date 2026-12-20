import Affine

/-! A class with three blocks gives rows. Two blocks of any
other class fix the first two columns. -/
namespace Cross
open Finset
variable {V : Type} [DecidableEq V] {F : Family V}
variable {C D T : Class V} {U W X : Block V}

structure Grid (C : Class V) (U W : Block V) where
  f : Cell → V
  inj : Function.Injective f
  full : C = rows f
  first : U = line f (const 0)
  second : W = line f (const 1)

theorem completion (b : X.card = 3) (d : Disjoint U W)
    (u : ∃ x ∈ X, x ∈ U) (w : ∃ x ∈ X, x ∈ W) :
    ∃ g : I → V, Function.Injective g ∧ univ.image g = X ∧ g 0 ∈ U ∧ g 1 ∈ W := by
  obtain ⟨a,ax,au⟩ := u
  obtain ⟨b',bx,bw⟩ := w
  have n : a ≠ b' := fun e => disjoint_left.mp d au (e.symm ▸ bw)
  have s : {a,b'} ⊆ X := insert_subset ax (singleton_subset_iff.mpr bx)
  have j : (X \ {a,b'}).card = 1 := by rw [card_sdiff_of_subset s,b]; simp [n]
  obtain ⟨c,z⟩ := card_pos.mp (show 0 < (X \ {a,b'}).card by omega)
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at z
  obtain ⟨cx,ca,cb⟩ := z
  let g : I → V := ![a,b',c]
  have p : Function.Injective g := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g,n,n.symm,ca,Ne.symm ca,cb,Ne.symm cb]
  refine ⟨g,p,eq_of_subset_of_card_le ?_ ?_,au,bw⟩
  · intro y h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    fin_cases i <;> assumption
  · rw [card_image_of_injOn p.injOn,b]; simp [I]

theorem grid_exists (h : Valid 3 F) (c : C ∈ F) (d : D ∈ F) (n : C ≠ D)
    (a : C.card = 3) (u : U ∈ D) (w : W ∈ D) (p : U ≠ W) :
    Nonempty (Grid C U W) := by
  let e := (equivFinOfCardEq a).symm
  let r (i : I) := (e i).val
  have own (i : I) : r i ∈ C := (e i).property
  have full (i : I) := completion (h.uniform c (own i)) (h.apart d u w p)
    (h.meet c d n (own i) u) (h.meet c d n (own i) w)
  choose g inj rg gu gw using full
  let f : Cell → V := fun x => g x.1 x.2
  have row_eq (i : I) : row f i = r i := rg i
  have injf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change g i x = g j y at eq
    by_cases t : i=j
    · subst j
      rw [inj i eq]
    · have ne : r i ≠ r j := fun q => t (e.injective (Subtype.ext q))
      have xi : g i x ∈ r i := by rw [← rg]; exact mem_image_of_mem _ (mem_univ _)
      have yj : g j y ∈ r j := by rw [← rg]; exact mem_image_of_mem _ (mem_univ _)
      exact (disjoint_left.mp (h.apart c (own i) (own j) ne) xi (eq.symm ▸ yj)).elim
  have col_eq (s : I) {Z : Block V} (z : Z ∈ D) (m : ∀ i, g i s ∈ Z) :
      Z = line f (const s) := by
    symm
    apply eq_of_subset_of_card_le
    · intro x t
      obtain ⟨i,_,rfl⟩ := mem_image.mp t
      rw [sym_const]
      exact m i
    · rw [h.uniform d z,line_size injf]
  refine ⟨f,injf,?_,col_eq _ u gu,col_eq _ w gw⟩
  ext A
  constructor
  · intro b
    obtain ⟨i,ei⟩ := e.surjective ⟨A,b⟩
    exact mem_image.mpr ⟨i,mem_univ _,(row_eq i).trans (congrArg Subtype.val ei)⟩
  · intro b
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    rw [row_eq]
    exact own i

namespace Grid
variable (g : Grid C U W)

theorem encode (h : Valid 3 F) (c : C ∈ F) (d : T ∈ F) (n : C ≠ T) (x : X ∈ T) :
    ∃ v, X = line g.f v := by
  have each (i : I) : ∃ j, g.f (i,j) ∈ X := by
    have m : row g.f i ∈ C := by simp only [g.full]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨z,s,t⟩ := h.meet c d n m x
    obtain ⟨j,_,rfl⟩ := mem_image.mp s
    exact ⟨j,t⟩
  choose f hf using each
  refine ⟨word f,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y l
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    rw [sym_word]
    exact hf i
  · rw [h.uniform d x,line_size g.inj]

theorem last (h : Valid 3 F) (c : C ∈ F) (d : D ∈ F) (n : C ≠ D)
    (u : U ∈ D) (w : W ∈ D) (x : X ∈ D) (m : X ≠ U) (p : X ≠ W) :
    X = line g.f (const 2) := by
  obtain ⟨v,e⟩ := g.encode h c d n x
  have fixed (i : I) : sym v i = 2 := by
    have z : g.f (i,sym v i) ∈ X := by rw [e]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have nz : sym v i ≠ 0 := by
      intro a
      apply disjoint_left.mp (h.apart d x u m) z
      simp only [g.first]
      exact mem_image.mpr ⟨i,mem_univ _,by rw [sym_const,a]⟩
    have no : sym v i ≠ 1 := by
      intro a
      apply disjoint_left.mp (h.apart d x w p) z
      simp only [g.second]
      exact mem_image.mpr ⟨i,mem_univ _,by rw [sym_const,a]⟩
    have q : ∀ i : I, i ≠ 0 → i ≠ 1 → i = 2 := by decide
    exact q _ nz no
  have y : v = const 2 := Prod.ext (fixed 0) (Prod.ext (fixed 1) (fixed 2))
  rw [e,y]

theorem encode_both (h : Valid 3 F) (c : C ∈ F) (d : D ∈ F) (t : T ∈ F)
    (n : C ≠ T) (r : T ≠ D) (u : U ∈ D) (w : W ∈ D) (x : X ∈ T) :
    ∃ v, X = line g.f v ∧ uses v 0 ∧ uses v 1 := by
  obtain ⟨v,e⟩ := g.encode h c t n x
  refine ⟨v,e,line_const g.inj ?_,line_const g.inj ?_⟩
  · rw [← e,← g.first]; exact h.meet t d r x u
  · rw [← e,← g.second]; exact h.meet t d r x w

end Grid
end Cross
