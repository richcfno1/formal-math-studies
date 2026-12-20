import Family

/-! Double counting permutations gives the Bollobás bound for the
number of classes at arbitrary uniformity. -/
namespace Cross
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {X Y S U : Block V} {F : Family V} {k : ℕ}

def pos (p : Equiv.Perm V) (x : V) := (Fintype.equivFin V (p x)).val

def early (X Y : Block V) : Finset (Equiv.Perm V) :=
  univ.filter (fun p => ∀ x ∈ X, ∀ y ∈ Y, pos p x < pos p y)

theorem early_iff (p : Equiv.Perm V) :
    p ∈ early X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, pos p x < pos p y := by
  simp [early]

theorem first_part (p : Equiv.Perm V) (h : k ≤ U.card) :
    ∃ S ∈ U.powersetCard k, p ∈ early S (U \ S) := by
  obtain ⟨A,a,b⟩ := exists_min_image (U.powersetCard k) (fun S => ∑ x ∈ S, pos p x)
    (powersetCard_nonempty.mpr h)
  refine ⟨A,a,(early_iff _).mpr ?_⟩
  intro x hx y hy
  obtain ⟨yu,ya⟩ := mem_sdiff.mp hy
  have n : y ∉ A.erase x := fun m => ya (mem_of_mem_erase m)
  have z : insert y (A.erase x) ∈ U.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset yu ((erase_subset _ _).trans (mem_powersetCard.mp a).1),?_⟩
    rw [card_insert_of_notMem n,card_erase_of_mem hx]
    have := (mem_powersetCard.mp a).2
    have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
    omega
  specialize b _ z
  rw [sum_insert n] at b
  have d := sum_erase_add A (pos p) hx
  have ne : pos p x ≠ pos p y := by
    intro e
    have eq := p.injective ((Fintype.equivFin V).injective (Fin.ext e))
    exact ya (eq ▸ hx)
  omega

theorem early_le (x : X ⊆ U) (a : S ⊆ U) (b : X.card = S.card) :
    (early S (U \ S)).card ≤ (early X (U \ X)).card := by
  let r := fun v => v ∈ U
  have e : (X.subtype r).card = (S.subtype r).card := by
    rw [card_subtype,card_subtype, filter_true_of_mem (fun _ h => x h),
      filter_true_of_mem (fun _ h => a h), b]
  obtain ⟨f,t⟩ := Equiv.Perm.exists_map_finset_eq _ _ e
  let g := Equiv.Perm.ofSubtype f
  have tr (v : V) (hv : v ∈ U) : g v ∈ S ↔ v ∈ X := by
    change r v at hv
    rw [show g v = (f ⟨v,hv⟩).val from Equiv.Perm.ofSubtype_apply_of_mem f hv,
      ← mem_subtype (p := r) (a := f ⟨v,hv⟩),← t,mem_map_equiv,f.symm_apply_apply,mem_subtype]
  apply card_le_card_of_injOn (fun p => p * g)
  · intro p hp
    rw [SetLike.mem_coe,early_iff]
    intro v hv w hw
    obtain ⟨wu,wx⟩ := mem_sdiff.mp hw
    have gu : g w ∈ U := by
      change r w at wu
      rw [show g w = (f ⟨w,wu⟩).val from Equiv.Perm.ofSubtype_apply_of_mem f wu]
      exact (f ⟨w,wu⟩).property
    exact (early_iff p).mp hp _ ((tr v (x hv)).mpr hv) _
      (mem_sdiff.mpr ⟨gu,mt (tr w wu).mp wx⟩)
  · exact fun _ _ _ _ e => mul_right_cancel e

theorem early_bound (a : X.card = k) (b : Y.card = k) (d : Disjoint X Y) :
    (univ : Finset (Equiv.Perm V)).card ≤ Nat.choose (2*k) k * (early X Y).card := by
  let U := X ∪ Y
  have m : U.card = 2*k := by rw [show U=X ∪ Y from rfl,card_union_of_disjoint d,a,b,two_mul]
  have t : U \ X = Y := by
    ext v
    simp only [U,mem_sdiff,mem_union]
    have : v ∈ X → v ∉ Y := fun h => disjoint_left.mp d h
    tauto
  calc
    _ ≤ ((U.powersetCard k).biUnion (fun S => early S (U \ S))).card := by
      apply card_le_card
      exact fun p _ => mem_biUnion.mpr (first_part p (by omega))
    _ ≤ ∑ S ∈ U.powersetCard k, (early S (U \ S)).card := card_biUnion_le
    _ ≤ ∑ _S ∈ U.powersetCard k, (early X Y).card := by
      apply sum_le_sum
      intro S s
      obtain ⟨sub,e⟩ := mem_powersetCard.mp s
      have j := early_le (show X ⊆ U from subset_union_left) sub (a.trans e.symm)
      rwa [t] at j
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,m]

def wins (C : Class V) : Finset (Equiv.Perm V) :=
  univ.filter (fun p => ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ p ∈ early X Y)

theorem class_bound (h : Valid k F) {C : Class V} (c : C ∈ F) :
    2 * (univ : Finset (Equiv.Perm V)).card ≤ Nat.choose (2*k) k * (wins C).card := by
  obtain ⟨X,x,Y,y,n⟩ := one_lt_card.mp (h.many c)
  have d := h.apart c x y n
  have a := early_bound (h.uniform c x) (h.uniform c y) d
  have b := early_bound (h.uniform c y) (h.uniform c x) d.symm
  have sub : early X Y ∪ early Y X ⊆ wins C := by
    intro p m
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp m with z|z
    · exact ⟨X,x,Y,y,n,z⟩
    · exact ⟨Y,y,X,x,n.symm,z⟩
  have dis : Disjoint (early X Y) (early Y X) := by
    apply disjoint_left.mpr
    intro p px py
    have := h.1
    obtain ⟨u,r⟩ := card_pos.mp (show 0 < X.card by rw [h.uniform c x]; omega)
    obtain ⟨v,s⟩ := card_pos.mp (show 0 < Y.card by rw [h.uniform c y]; omega)
    exact lt_asymm ((early_iff _).mp px u r v s) ((early_iff _).mp py v s u r)
  have j := card_le_card sub
  rw [card_union_of_disjoint dis] at j
  rw [two_mul]
  apply le_trans (add_le_add a b)
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ j

theorem bollobas (h : Valid k F) : 2 * F.card ≤ Nat.choose (2*k) k := by
  have dis : (↑F : Set (Class V)).PairwiseDisjoint wins := by
    intro C c D d n
    apply disjoint_left.mpr
    intro p u v
    obtain ⟨X,x,Y,y,_,l⟩ := (mem_filter.mp u).2
    obtain ⟨A,a,B,b,_,r⟩ := (mem_filter.mp v).2
    obtain ⟨i,ix,ib⟩ := h.meet c d n x b
    obtain ⟨j,jy,ja⟩ := h.meet c d n y a
    exact lt_asymm ((early_iff _).mp l i ix j jy) ((early_iff _).mp r j ja i ib)
  have le := sum_le_sum (s := F) (fun _ c => class_bound h c)
  rw [sum_const,smul_eq_mul,← mul_sum,← card_biUnion dis] at le
  have v := le.trans (Nat.mul_le_mul_left _ (card_le_card (subset_univ _)))
  rw [← mul_assoc,mul_comm F.card] at v
  exact Nat.le_of_mul_le_mul_right v (card_pos.mpr univ_nonempty)

end
end Cross
