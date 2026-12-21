import Products
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Perm

/-!
# Mixtures of uniform laws on fibers

When a union corresponds to the join of two labels, one may mix arbitrary
uniform fiber laws whose fiber sizes strictly decrease on every proper
extension of the selected label. The families may even overlap.
-/

namespace FranklProduct
open Finset
open scoped Classical

variable {I J L : Type} [Fintype I] [Fintype J] [DecidableEq J]

def box (A : L → Family I) (b : J → L) : Family (J × I) :=
  (Fintype.piFinset fun t => A (b t)).image Function.uncurry

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem uncurry_box_inj :
    Function.Injective (Function.uncurry : (J → I → Bool) → J × I → Bool) :=
  fun _ _ e => funext fun i => funext fun j => congrFun e (i,j)

theorem box_mem (A : L → Family I) (b : J → L) (x : J × I → Bool) :
    x ∈ box A b ↔ ∀ j, (fun i => x (j,i)) ∈ A (b j) := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact Fintype.mem_piFinset.mp hf
  · exact fun h => mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr h, rfl⟩

theorem box_card (A : L → Family I) (b : J → L) :
    (box A b).card = ∏ j, (A (b j)).card := by
  rw [box, card_image_of_injective _ uncurry_box_inj, Fintype.card_piFinset]

theorem box_freq (A : L → Family I) (b : J → L) (t : J) (i : I) :
    freq (box A b) (t,i) * (A (b t)).card =
      freq (A (b t)) i * (box A b).card := by
  let f : J → Family I := fun j =>
    if j = t then (A (b j)).filter (fun x => x i = true) else A (b j)
  have he : ((Fintype.piFinset fun j => A (b j)).filter fun x => x t i = true) =
      Fintype.piFinset f := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hi⟩ j
      by_cases hj : j = t
      · subst j; simp [f, hx, hi]
      · simp [f, hj, hx]
    · intro h
      have ht := h t
      simp only [f, ite_true, mem_filter] at ht
      refine ⟨fun j => ?_, ht.2⟩
      by_cases hj : j = t
      · subst j; exact ht.1
      · simpa [f, hj] using h j
  rw [box_card, freq, box, filter_image, card_image_of_injective _ uncurry_box_inj]
  change ((Fintype.piFinset fun j => A (b j)).filter fun x => x t i = true).card * _ = _
  rw [he, Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ t),
    ← prod_erase_mul univ (fun j => (A (b j)).card) (mem_univ t)]
  have hh : (∏ j ∈ univ.erase t, (f j).card) =
      ∏ j ∈ univ.erase t, (A (b j)).card :=
    prod_congr rfl fun j hj => by simp [f, (mem_erase.mp hj).1]
  rw [hh, show (f t).card = freq (A (b t)) i by simp [freq,f]]
  ring

variable [Fintype L] [SemilatticeSup L]

noncomputable def orbit (a : J → L) : Finset (J → L) :=
  univ.filter fun b => ∃ e : Equiv.Perm J, b = a ∘ e

noncomputable def above (a : J → L) : Finset (J → L) :=
  univ.filter fun b => ∃ e : Equiv.Perm J, ∀ t, a (e t) ≤ b t

variable {A : L → Family I} {a : J → L}

omit [SemilatticeSup L] in
theorem in_orbit (a b : J → L) :
    b ∈ orbit a ↔ ∃ e : Equiv.Perm J, b = a ∘ e := by simp [orbit]

theorem in_above (a b : J → L) :
    b ∈ above a ↔ ∃ e : Equiv.Perm J, ∀ t, a (e t) ≤ b t := by simp [above]

theorem compatible_boxes
    (hc : ∀ l m, ∀ x ∈ A l, ∀ y ∈ A m, join x y ∈ A (l ⊔ m)) (a : J → L) :
    Compatible ((above a).image (box A)) := by
  intro S hS T hT
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hS
  obtain ⟨d,_,rfl⟩ := mem_image.mp hT
  obtain ⟨e,he⟩ := (in_above _ _).mp hb
  refine ⟨box A (fun t => b t ⊔ d t), mem_image_of_mem _ ((in_above _ _).mpr
    ⟨e,fun t => le_sup_of_le_left (he t)⟩),?_⟩
  intro x hx y hy
  exact (box_mem _ _ _).mpr fun j =>
    hc _ _ _ ((box_mem _ _ _).mp hx j) _ ((box_mem _ _ _).mp hy j)

def Strict (A : L → Family I) (a : J → L) : Prop :=
  ∀ j l, a j < l → (A l).card < (A (a j)).card

omit [SemilatticeSup L] in
theorem orbit_card (A : L → Family I) {a b : J → L} (hb : b ∈ orbit a) :
    (box A b).card = (box A a).card := by
  obtain ⟨e,rfl⟩ := (in_orbit _ _).mp hb
  rw [box_card, box_card]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

theorem strictly_smaller
    (hA : ∀ l, 0 < (A l).card) (hs : Strict A a)
    {b : J → L} (hb : b ∈ above a) (hn : b ∉ orbit a) :
    (box A b).card < (box A a).card := by
  obtain ⟨e,he⟩ := (in_above _ _).mp hb
  have heq : a ∘ e ∈ orbit a := (in_orbit _ _).mpr ⟨e,rfl⟩
  rw [← orbit_card A heq, box_card, box_card]
  refine prod_lt_prod₀ (fun j _ => hA _) (fun j _ => ?_) ?_
  · exact (he j).eq_or_lt.elim (fun h => by simp [Function.comp_apply,h])
      (fun h => (hs (e j) _ h).le)
  · have hex : ∃ j, a (e j) < b j := by
      by_contra! h
      exact hn ((in_orbit _ _).mpr ⟨e,funext fun j => ((he j).eq_or_lt.resolve_right (h j)).symm⟩)
    obtain ⟨j,hj⟩ := hex
    exact ⟨j,mem_univ _,hs (e j) _ hj⟩

theorem big_boxes (hA : ∀ l, 0 < (A l).card) (hs : Strict A a)
    {n : ℕ} (hn : (box A a).card = n+1) :
    big ((above a).image (box A)) n = (orbit a).image (box A) := by
  ext S
  rw [big, mem_filter]
  constructor
  · rintro ⟨hS,hc⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hS
    refine mem_image_of_mem _ ?_
    by_contra h
    have := strictly_smaller hA hs hb h
    omega
  · intro hS
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hS
    refine ⟨mem_image_of_mem _ ?_,(orbit_card A hb).trans hn⟩
    obtain ⟨e,rfl⟩ := (in_orbit _ _).mp hb
    exact (in_above _ _).mpr ⟨e,fun _ => le_rfl⟩

omit [Fintype L] [SemilatticeSup L] in
theorem box_inj (hA : ∀ l, 0 < (A l).card) (hinj : Function.Injective A) :
    Function.Injective (box A : (J → L) → Family (J × I)) := by
  have h {b d : J → L} (he : box A b = box A d) (t : J) : A (b t) ⊆ A (d t) := by
    intro x hx
    choose f hf using fun u : J => card_pos.mp (hA (b u))
    let g := fun u : J => if u = t then x else f u
    have hg : Function.uncurry g ∈ box A b := by
      rw [box_mem]
      intro u
      change g u ∈ _
      by_cases hu : u = t
      · subst u; simpa [g]
      · simpa [g,hu] using hf u
    rw [he,box_mem] at hg
    have ht : g t ∈ A (d t) := hg t
    simpa [g] using ht
  intro b d he
  exact funext fun t => hinj (Subset.antisymm (h he t) (h he.symm t))

omit [Fintype L] [SemilatticeSup L] in
theorem freq_equiv (hA : ∀ l, 0 < (A l).card)
    (b : J → L) (e : Equiv.Perm J) (t : J) (i : I) :
    freq (box A (b ∘ e)) (t,i) = freq (box A b) (e t,i) := by
  have he : (box A (b ∘ e)).card = (box A b).card := by
    rw [box_card, box_card]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  apply Nat.eq_of_mul_eq_mul_right (hA (b (e t)))
  exact (box_freq A (b ∘ e) t i).trans (by rw [he, box_freq]; rfl)

omit [SemilatticeSup L] in
theorem orbit_average (hA : ∀ l, 0 < (A l).card) (a : J → L) (i : I) (t : J) :
    Fintype.card J * (∑ b ∈ orbit a, freq (box A b) (t,i)) =
      (orbit a).card * ∑ j, freq (box A a) (j,i) := by
  have hs (u : J) : (∑ b ∈ orbit a, freq (box A b) (t,i)) =
      ∑ b ∈ orbit a, freq (box A b) (u,i) := by
    let e := Equiv.swap t u
    have mem (b : J → L) (hb : b ∈ orbit a) : b ∘ e ∈ orbit a := by
      obtain ⟨f,rfl⟩ := (in_orbit _ _).mp hb
      exact (in_orbit _ _).mpr ⟨e.trans f,rfl⟩
    have twice (b : J → L) : (b ∘ e) ∘ e = b := by
      funext j; simp [e]
    refine sum_bij' (fun b _ => b ∘ e) (fun b _ => b ∘ e) mem mem
      (fun b _ => twice b) (fun b _ => twice b) ?_
    intro b _
    rw [freq_equiv hA]
    simp [e]
  have ht (b : J → L) (hb : b ∈ orbit a) :
      (∑ j, freq (box A b) (j,i)) = ∑ j, freq (box A a) (j,i) := by
    obtain ⟨e,rfl⟩ := (in_orbit _ _).mp hb
    exact Fintype.sum_equiv e _ _ fun j => freq_equiv hA _ _ _ _
  rw [← sum_const_nat ht, sum_comm]
  rw [sum_const_nat (fun u (_ : u ∈ (univ : Finset J)) => (hs u).symm), card_univ]

/-- For any finite list of eligible labels, some element has average frequency
at least c/d in the listed fibers. The common denominator for the frequencies
is the cardinality of the product of the listed families. -/
theorem Bound.tilt [DecidableEq I] {c d : ℕ} (h : Bound c d)
    (hA : ∀ l, 0 < (A l).card) (hinj : Function.Injective A)
    (hc : ∀ l m, ∀ x ∈ A l, ∀ y ∈ A m, join x y ∈ A (l ⊔ m))
    (hs : Strict A a)
    (hu : ∃ t, ∃ x ∈ A (a t), ∃ i, x i = true) :
    ∃ i, c * Fintype.card J * (box A a).card ≤ d * ∑ t, freq (box A a) (t,i) := by
  have hpos : 0 < (box A a).card := by
    rw [box_card]
    exact prod_pos fun _ _ => hA _
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  change (box A a).card = n + 1 at hn
  have hst : ∀ S ∈ (above a).image (box A), S.card ≤ n+1 := by
    intro S hS
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hS
    by_cases ho : b ∈ orbit a
    · exact ((orbit_card A ho).trans hn).le
    · exact (strictly_smaller hA hs hb ho).le.trans hn.le
  have hsup : ∃ S ∈ (above a).image (box A), ∃ x ∈ S, ∃ u, x u = true := by
    obtain ⟨t,x,hx,i,hi⟩ := hu
    choose f hf using fun u : J => card_pos.mp (hA (a u))
    let g := fun u : J => if u = t then x else f u
    have ha : a ∈ above a := (in_above _ _).mpr ⟨Equiv.refl _,fun _ => le_rfl⟩
    refine ⟨box A a,mem_image_of_mem _ ha,Function.uncurry g,?_,(t,i),?_⟩
    · apply (box_mem _ _ _).mpr
      intro u
      change g u ∈ _
      by_cases hu : u = t
      · subst u; simpa [g]
      · simpa [g,hu] using hf u
    · simp [Function.uncurry,g,hi]
  obtain ⟨⟨t,i⟩,hi⟩ := h.transfer (compatible_boxes hc a) hsup hst
  rw [big_boxes hA hs hn, card_image_of_injective _ (box_inj hA hinj),
      sum_image (box_inj hA hinj).injOn, ← hn] at hi
  have ho : 0 < (orbit a).card := card_pos.mpr ⟨a,(in_orbit _ _).mpr ⟨Equiv.refl _,rfl⟩⟩
  refine ⟨i,Nat.le_of_mul_le_mul_left ?_ ho⟩
  have hz := Nat.mul_le_mul_left (Fintype.card J) hi
  have he := congrArg (d * ·) (orbit_average hA a i t)
  linarith only [hz,he]

end FranklProduct
