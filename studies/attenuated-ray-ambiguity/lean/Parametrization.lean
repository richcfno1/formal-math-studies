import Masks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RayMask

variable {S : Mask} {N : ℕ} {F G : Grid} {p : Plan} {l : List Channel}

theorem factorization (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten) :
    On S F ∧ Hidden N p F ↔ ∃ G, On (core S p.flatten) G ∧ weave p.flatten G = F := by
  constructor
  · rintro ⟨hf,hq⟩
    have he := (packet_iff (bounded_on hf) (ends_on hf ht) hp).mp hq
    exact ⟨_,shrink_all (by rw [weave_sweep]; exact hf) hp.1 he hs,weave_sweep _ _⟩
  · rintro ⟨G,hg,rfl⟩
    have hf := weave_on hg
    refine ⟨hf,(packet_iff (bounded_on hf) (ends_on hf ht) hp).mpr ?_⟩
    rw [sweep_weave]
    exact ends_on hg (fun x hx => ht _ (core_sub _ _ hx))

def pixel (a : Point) : Grid →ₗ[ℚ] ℚ where
  toFun F := F a.1 a.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def delta (d : Channel) : Grid →ₗ[ℚ] Grid where
  toFun := diff d
  map_add' F G := by
    funext n y
    cases n with
    | zero => rfl
    | succ n => simp only [Pi.add_apply,diff]; ring
  map_smul' a F := by
    funext n y
    cases n with
    | zero => rfl
    | succ n => simp only [Pi.smul_apply,smul_eq_mul,diff,RingHom.id_apply]; ring

def productMap : List Channel → Grid →ₗ[ℚ] Grid
  | [] => LinearMap.id
  | d::l => (delta d).comp (productMap l)

theorem product_eq (l : List Channel) (F : Grid) : productMap l F = weave l F := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change diff d (productMap l F) = _
    rw [ih]
    rfl

def embed (S : Mask) : (↥S → ℚ) →ₗ[ℚ] Grid where
  toFun x n y := if h : (n,y) ∈ S then x ⟨(n,y),h⟩ else 0
  map_add' x z := by
    funext n y
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext n y
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> simp

theorem embed_at (x : ↥S → ℚ) (a : ↥S) : pixel a (embed S x) = x a := by
  simp [embed,pixel,a.property]

theorem embedded (x : ↥S → ℚ) : On S (embed S x) := by
  intro n y h
  by_contra hn
  simp [embed,hn] at h

theorem coordinates (hf : On S F) : embed S (fun a => pixel a F) = F := by
  funext n y
  by_cases h : (n,y) ∈ S
  · simp [embed,h,pixel]
  · have hz : F n y = 0 := by_contra fun he => h (hf n y he)
    simp [embed,h,hz]

def synth (S : Mask) (l : List Channel) :
    (↥(core S l) → ℚ) →ₗ[ℚ] Grid :=
  (productMap l).comp (embed (core S l))

def ghosts (S : Mask) (l : List Channel) : Submodule ℚ Grid := LinearMap.range (synth S l)

theorem synth_eq (x : ↥(core S l) → ℚ) :
    synth S l x = weave l (embed (core S l) x) := product_eq _ _

theorem synth_injective (S : Mask) (l : List Channel) :
    Function.Injective (synth S l) := by
  intro x y he
  rw [synth_eq,synth_eq] at he
  have ht := congrArg (sweep l) he
  rw [sweep_weave,sweep_weave] at ht
  funext a
  rw [← embed_at x a,ht,embed_at]

theorem ghosts_iff (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten) :
    F ∈ ghosts S p.flatten ↔ On S F ∧ Hidden N p F := by
  rw [factorization hp ht hs]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,embedded x,(synth_eq x).symm⟩
  · rintro ⟨G,hg,rfl⟩
    exact ⟨_,(synth_eq (fun a => pixel a G)).trans (congrArg _ (coordinates hg))⟩

instance finiteGhosts (S : Mask) (l : List Channel) : FiniteDimensional ℚ (ghosts S l) :=
  Module.Finite.range _

theorem dimension (S : Mask) (l : List Channel) :
    Module.finrank ℚ (ghosts S l) = (core S l).card := by
  rw [ghosts,LinearMap.finrank_range_of_inj (synth_injective S l),Module.finrank_pi,
    Fintype.card_coe]

end RayMask
