import Parametrization

namespace RayMask

variable {N : ℕ} {F G : Grid} {p : Plan} {S : Mask} {l : List Channel}

def Agree (N : ℕ) (p : Plan) (F G : Grid) :=
  ∀ l ∈ p, ∀ i < l.length, ∀ y, sweep (l.take (i+1)) F N y = sweep (l.take (i+1)) G N y

theorem sweep_sub (l : List Channel) (F G : Grid) : sweep l (F-G) = sweep l F - sweep l G := by
  have hi : Function.Injective (weave l) :=
    Function.LeftInverse.injective (sweep_weave l)
  apply hi
  rw [weave_sweep,← product_eq,map_sub,product_eq,product_eq,weave_sweep,weave_sweep]

theorem agree_iff : Agree N p F G ↔ Hidden N p (F-G) := by
  simp only [Agree,Hidden,readings_stages,sweep_sub,Pi.sub_apply,sub_eq_zero]

theorem sub_on (hf : On S F) (hg : On S G) : On S (F-G) := by
  intro n y h
  by_contra ha
  have h₁ : F n y = 0 := by_contra fun he => ha (hf n y he)
  have h₂ : G n y = 0 := by_contra fun he => ha (hg n y he)
  simp [h₁,h₂] at h

theorem same_data (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten)
    (hf : On S F) (hg : On S G) : Agree N p F G ↔ F-G ∈ ghosts S p.flatten := by
  rw [ghosts_iff hp ht hs,agree_iff,and_iff_right (sub_on hf hg)]

theorem leading (l : List Channel) (n : ℕ) (h : ∀ i < n, ∀ y, F i y = 0) (y : ℤ) :
    weave l F n y = F n y := by
  induction l generalizing n y with
  | nil => rfl
  | cons d l ih =>
    cases n with
    | zero => exact ih 0 h y
    | succ n =>
      rw [weave,diff,ih _ h,ih n (fun i hi => h i (by omega)),h n (by omega),mul_zero,sub_zero]

theorem core_unique (h : F ∈ ghosts S l) (hp : ∀ a ∈ core S l, pixel a F = 0) : F = 0 := by
  obtain ⟨x,rfl⟩ := h
  rw [synth_eq] at hp ⊢
  have hz (n : ℕ) (y : ℤ) : embed (core S l) x n y = 0 := by
    induction n using Nat.strong_induction_on generalizing y with
    | ind n ih =>
      by_contra hne
      have he := hp _ (embedded x n y hne)
      change weave l _ n y = 0 at he
      exact hne ((leading l n ih y).symm.trans he)
  rw [← product_eq, show embed (core S l) x = 0 from funext fun n => funext (hz n),map_zero]

def restrictCore (S : Mask) (l : List Channel) :
    (ghosts S l) →ₗ[ℚ] (↥(core S l) → ℚ) where
  toFun F a := pixel a F.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem core_coordinates (S : Mask) (l : List Channel) :
    Function.Bijective (restrictCore S l) := by
  have hin : Function.Injective (restrictCore S l) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F h
    apply Subtype.ext
    exact core_unique F.property (fun a ha => congrFun h ⟨a,ha⟩)
  have he : Module.finrank ℚ (ghosts S l) = Module.finrank ℚ (↥(core S l) → ℚ) := by
    rw [dimension,Module.finrank_pi,Fintype.card_coe]
  exact ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hin⟩

theorem calibrated (hp : Good p) (ht : Within S N) (hs : ConvexFor S p.flatten)
    (hf : On S F) (values : ↥(core S p.flatten) → ℚ) :
    ∃! G, On S G ∧ Agree N p G F ∧ ∀ a : ↥(core S p.flatten), pixel a G = values a := by
  obtain ⟨U,hu⟩ := (core_coordinates S p.flatten).2 (fun a => values a - pixel a F)
  have ho := ((ghosts_iff hp ht hs).mp U.property).1
  have ha : On S (U.val + F) := by
    intro n y h
    by_cases hz : F n y = 0
    · exact ho n y (by simpa [hz] using h)
    · exact hf n y hz
  have he : Agree N p (U.val + F) F := by
    rw [same_data hp ht hs ha hf,add_sub_cancel_right]
    exact U.property
  have hc (a : ↥(core S p.flatten)) : pixel a (U.val + F) = values a := by
    have hd : pixel a U.val = values a - pixel a F := congrFun hu a
    rw [map_add,hd,sub_add_cancel]
  refine ⟨_,⟨ha,he,hc⟩,?_⟩
  rintro G ⟨hg,htg,hv⟩
  have hag : Agree N p G (U.val+F) :=
    fun m hm i hi y => (htg m hm i hi y).trans (he m hm i hi y).symm
  apply sub_eq_zero.mp
  apply core_unique ((same_data hp ht hs hg ha).mp hag)
  intro a haa
  rw [map_sub,hv ⟨a,haa⟩,hc ⟨a,haa⟩,sub_self]

end RayMask
