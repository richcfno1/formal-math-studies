import Tilt
import Mathlib.Data.Fintype.Sum

/-!
# Tilting a minority pivot

Every universal rational bound for the uniform measure on a union-closed
family is valid for all rational tilts of a pivot whose frequency lies in
(0, 1/2). Each fiber is sampled uniformly after the tilted pivot choice.
-/

namespace FranklProduct
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {c d : ℕ}

/-- The two fibers can even overlap, as long as the smaller absorbs unions
with the larger. The mixture weights are m/(m+n) and n/(m+n). -/
theorem Bound.mix (h : Bound c d) (U V : Family I)
    (hU : ∀ x ∈ U, ∀ y ∈ U, join x y ∈ U)
    (hV : ∀ x ∈ V, ∀ y ∈ V, join x y ∈ V)
    (hUV : ∀ x ∈ U, ∀ y ∈ V, join x y ∈ V)
    (hv : 0 < V.card) (hu : V.card < U.card) (m n : ℕ) :
    ∃ i, c * (m+n) * U.card * V.card ≤
      d * (m * freq U i * V.card + n * freq V i * U.card) := by
  have hnU : 1 < U.card := by omega
  obtain ⟨x,hx,hne⟩ := exists_mem_ne hnU (fun _ => false)
  have hx' : ∃ i, x i = true := by
    by_contra! he
    exact hne (funext fun i => by simpa using he i)
  obtain ⟨i₀, hi₀⟩ := hx'
  by_cases hm : m+n = 0
  · exact ⟨i₀, by simp [hm]⟩
  let J := Fin m ⊕ Fin n
  let a : J → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let A : Bool → Family I := fun l => if l then V else U
  have hp (l : Bool) : 0 < (A l).card := by
    cases l
    · exact hv.trans hu
    · exact hv
  have hinj : Function.Injective A := by
    intro l k he
    have he' := congrArg Finset.card he
    cases l <;> cases k <;> simp [A] at he' ⊢ <;> omega
  have hc (l k : Bool) : ∀ x ∈ A l, ∀ y ∈ A k, join x y ∈ A (l ⊔ k) := by
    cases l <;> cases k
    · exact hU
    · exact hUV
    · intro x hx y hy
      have he : join x y = join y x := funext fun i => Bool.or_comm _ _
      rw [he]
      exact hUV _ hy _ hx
    · exact hV
  have hs : Strict A a := by
    intro j l he
    cases ha : a j <;> cases l <;> rw [ha] at he
    · exact (lt_irrefl _ he).elim
    · exact hu
    · exact (show ¬ true < false by decide) he |>.elim
    · exact (lt_irrefl _ he).elim
  have ht : Nonempty J := Fintype.card_pos_iff.mp (by
    simp only [J, Fintype.card_sum, Fintype.card_fin]; omega)
  have hsupp : ∃ t, ∃ y ∈ A (a t), ∃ i, y i = true := by
    obtain ⟨t⟩ := ht
    refine ⟨t,?_⟩
    cases t with
    | inl u => exact ⟨x,hx,i₀,hi₀⟩
    | inr u =>
      obtain ⟨y,hy⟩ := card_pos.mp hv
      exact ⟨join x y, hUV _ hx _ hy,i₀,by simp [join, hi₀]⟩
  obtain ⟨i,hi⟩ := h.tilt hp hinj hc hs hsupp
  let N := (box A a).card
  have hN : 0 < N := by
    unfold N
    rw [box_card]
    exact prod_pos fun _ _ => hp _
  have eq : (∑ t, freq (box A a) (t,i)) * (U.card * V.card) =
      (m * freq U i * V.card + n * freq V i * U.card) * N := by
    rw [sum_mul, Fintype.sum_sum_type]
    have eu (t : Fin m) :
        freq (box A a) (Sum.inl t,i) * (U.card * V.card) = freq U i * N * V.card := by
      rw [← Nat.mul_assoc]
      exact congrArg (· * V.card) (box_freq A a (Sum.inl t) i)
    have ev (t : Fin n) :
        freq (box A a) (Sum.inr t,i) * (U.card * V.card) = freq V i * N * U.card := by
      rw [Nat.mul_comm U.card V.card, ← Nat.mul_assoc]
      exact congrArg (· * U.card) (box_freq A a (Sum.inr t) i)
    simp only [eu,ev,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin]
    ring
  have hh : Fintype.card J = m+n := by simp [J]
  rw [hh] at hi
  refine ⟨i,Nat.le_of_mul_le_mul_right ?_ hN⟩
  have ht' := Nat.mul_le_mul_right (U.card * V.card) hi
  rw [Nat.mul_assoc d, eq] at ht'
  unfold N at *
  linarith only [ht']

/-- Every rational tilt of a minority pivot preserves the same universal bound. -/
theorem Bound.pivot (h : Bound c d) (F : Family I)
    (hF : ∀ x ∈ F, ∀ y ∈ F, join x y ∈ F)
    (j : I) (hj : 0 < freq F j) (hsmall : 2 * freq F j < F.card) (m n : ℕ) :
    let U := F.filter (fun x => x j ≠ true)
    let V := F.filter (fun x => x j = true)
    ∃ i, c * (m+n) * U.card * V.card ≤
      d * (m * freq U i * V.card + n * freq V i * U.card) := by
  apply h.mix _ _ _ _ _ hj _ m n
  · intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hF _ hx _ hy,by simp [join,hx',hy']⟩
  · intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hF _ hx _ hy,by simp [join,hx']⟩
  · intro x hx y hy
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hF _ hx _ hy,by simp [join,hy']⟩
  · have hsum := card_filter_add_card_filter_not (s := F) (fun x => x j = true)
    unfold freq at hsmall
    change (F.filter fun x => x j = true).card <
      (F.filter fun x => ¬x j = true).card
    omega

/-- A two-family criterion for Frankl's conjecture. -/
def PairCriterion : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (U V : Family I),
    (∀ x ∈ U, ∀ y ∈ U, join x y ∈ U) →
    (∀ x ∈ V, ∀ y ∈ V, join x y ∈ V) →
    (∀ x ∈ U, ∀ y ∈ V, join x y ∈ V) →
    0 < V.card → V.card < U.card →
    ∃ i, U.card * V.card ≤ freq U i * V.card + freq V i * U.card

theorem frankl_iff_pair : Bound 1 2 ↔ PairCriterion := by
  constructor
  · intro h J _ _ U V hu hv huv hp hl
    obtain ⟨i,hi⟩ := h.mix U V hu hv huv hp hl 1 1
    exact ⟨i, by linarith only [hi]⟩
  · intro h J _ _ F hn hc
    let z : J → Bool := fun _ => false
    let U := insert z F
    let V := F.erase z
    have hU : ∀ x ∈ U, ∀ y ∈ U, join x y ∈ U := by
      intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx
      · have he : join z y = y := funext fun i => by simp [join,z]
        exact he.symm ▸ hy
      rcases mem_insert.mp hy with rfl | hy
      · have he : join x z = x := funext fun i => by simp [join,z]
        exact he.symm ▸ mem_insert_of_mem hx
      exact mem_insert_of_mem (hc _ hx _ hy)
    have hVU : V ⊆ U := (erase_subset _ _).trans (subset_insert _ _)
    have hUV : ∀ x ∈ U, ∀ y ∈ V, join x y ∈ V := by
      intro x hx y hy
      have hz : join x y ≠ z := by
        intro he
        apply (mem_erase.mp hy).1
        funext i
        have hi := congrFun he i
        simp [join,z] at hi ⊢
        exact hi.2
      exact mem_erase.mpr ⟨hz,(mem_insert.mp (hU x hx y (hVU hy))).resolve_left hz⟩
    have hV : ∀ x ∈ V, ∀ y ∈ V, join x y ∈ V := fun x hx => hUV x (hVU hx)
    obtain ⟨x,hx,t,ht⟩ := hn
    have hp : 0 < V.card := card_pos.mpr ⟨x,mem_erase.mpr
      ⟨fun e => by rw [e] at ht; contradiction,hx⟩⟩
    have he : U.card = V.card + 1 := by
      have heq : U = insert z V := by
        ext y
        by_cases hy : y = z <;> simp [U,V,hy]
      rw [heq,card_insert_of_notMem (notMem_erase z F)]
    obtain ⟨i,hi⟩ := h J U V hU hV hUV hp (by omega)
    have heU : freq U i = freq F i := by
      simp [freq,U,filter_insert,z]
    have heV : freq V i = freq F i := by
      unfold freq V
      congr 1
      ext y
      simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h =>
        ⟨⟨fun e => by rw [e] at h; exact Bool.false_ne_true h.2,h.1⟩,h.2⟩⟩
    rw [heU,heV,he] at hi
    refine ⟨i,?_⟩
    have hF : F.card ≤ V.card + 1 := he ▸ (card_le_card (subset_insert z F))
    by_contra! hlt
    have hsmall : 2 * freq F i ≤ V.card := by omega
    nlinarith only [hi,hsmall,hp,Nat.mul_le_mul_right V.card hsmall]

end FranklProduct
