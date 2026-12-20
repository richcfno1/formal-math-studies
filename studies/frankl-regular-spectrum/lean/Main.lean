import Pivot
import Threshold
import Mathlib.Data.Finset.Max

/-! Connecting the threshold test to the usual formulation with unused points allowed. -/

namespace Spectrum

open Finset

/-- The universal frequency bound for a finite family containing a nonempty member.
The ambient type can include unused points and need not be finite. -/
def Universal (a b : ℕ) : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ x, a * F.card ≤ b * degree F x

def Frankl : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ x, F.card ≤ 2 * degree F x

variable {a b k : ℕ}

theorem universal_iff : Universal a b ↔ ¬ Below false a b := by
  constructor
  · intro h hbad
    obtain ⟨α,_,_,F,r,⟨x⟩,hF,hl⟩ := hbad
    obtain ⟨y,hy⟩ := h α F ⟨univ,hF.top,x,mem_univ _⟩ hF.closed
    exact (hl y).not_ge hy
  · intro h α _ F hn hc
    by_contra hh
    apply h
    obtain ⟨A,hA,x,hx⟩ := hn
    obtain ⟨V,hV,hmax⟩ := F.exists_max_image card ⟨A,hA⟩
    have hsub (B : Finset α) (hB : B ∈ F) : B ⊆ V := by
      have he : V = V ∪ B :=
        eq_of_subset_of_card_le subset_union_left (hmax _ (hc _ hV _ hB))
      exact he.symm ▸ (show B ⊆ V ∪ B from subset_union_right)
    let e : ↥V → α := Subtype.val
    let G := F.image (liftRow e)
    have hi : Set.InjOn (liftRow e) ↑F := by
      intro S hS T hT he
      ext y
      by_cases hy : y ∈ V
      · have hr := Finset.ext_iff.mp he (⟨y,hy⟩ : ↥V)
        simpa only [mem_lift,e] using hr
      · exact iff_of_false (fun hs => hy (hsub _ hS hs)) (fun ht => hy (hsub _ hT ht))
    have hn' : Nonempty ↥V := ⟨⟨x,hsub _ hA hx⟩⟩
    obtain ⟨y,_,hy⟩ := univ.exists_min_image
      (fun y : ↥V => (G.filter (fun S => y ∉ S)).card) univ_nonempty
    refine ⟨↥V,_,_,G,_,hn',⟨?_,?_,fun z => hy z (mem_univ _),⟨y,rfl⟩,by simp⟩,?_⟩
    · refine mem_image.mpr ⟨V,hV,?_⟩
      ext z
      simp [e,z.property]
    · intro B hB C hC
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hB
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hC
      refine mem_image.mpr ⟨_,hc _ hS _ hT,?_⟩
      ext
      simp
    · intro z
      have hlt : b * degree F (e z) < a * F.card := lt_of_not_ge (fun hz => hh ⟨_,hz⟩)
      unfold degree G
      rw [filter_image,card_image_of_injOn (hi.mono (show
        ↑(F.filter (fun S => z ∈ liftRow e S)) ⊆ (↑F : Set (Finset α))
        from fun _ hs => (mem_filter.mp hs).1)),card_image_of_injOn hi]
      simpa only [mem_lift,degree] using hlt

theorem universal_test (hab : a < b) (hk : 0 < k) :
    Universal a b ↔ ¬ ExactAt false a b k := by
  rw [universal_iff, threshold_iff hab hk]

theorem frankl_iff (hk : 0 < k) : Frankl ↔ ¬ ExactAt false 1 2 k := by
  simpa only [Frankl, Universal, one_mul] using universal_test (by decide : 1 < 2) hk

/-- A six-row witness with deletion radius two. -/
theorem four_points :
    ∃ G : Finset (Finset (Fin 4)), Stable true G 2 2 ∧ G.card = 6 ∧
      ∀ x, degree G x = 4 := by
  let π : Fin 4 → Fin 1 := fun _ => 0
  have ht : Thick π 2 := by
    intro x
    exact ⟨id,Function.injective_id,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨hr,hm⟩ := stable_pad binary ht (by decide)
  have hc : ({∅,univ} : Finset (Finset (Fin 1))).card + Fintype.card (Fin 4) = 6 := by decide
  refine ⟨_,hr,hm.trans hc,?_⟩
  intro x
  have := hr.reg.count x
  omega

open FranklProduct

/-- Identification of the two incidence representations used for products. -/
theorem boolean_iff : Universal a b ↔ Bound a b := by
  constructor
  · intro h I _ _ F hn hc
    let f (x : I → Bool) := univ.filter (fun i => x i = true)
    have hi : Function.Injective f := by
      intro x y he
      funext j
      have hj := Finset.ext_iff.mp he j
      simp only [f,mem_filter,mem_univ,true_and] at hj
      exact Bool.eq_iff_iff.mpr hj
    obtain ⟨x,hx,j,hj⟩ := hn
    have hne : ∃ S ∈ F.image f, S.Nonempty :=
      ⟨_,mem_image_of_mem f hx,j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩
    have hu : ∀ A ∈ F.image f, ∀ B ∈ F.image f, A ∪ B ∈ F.image f := by
      intro A hA B hB
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hA
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hB
      refine mem_image.mpr ⟨_,hc y hy z hz,?_⟩
      ext
      simp [f,FranklProduct.join]
    obtain ⟨i,hi'⟩ := h I _ hne hu
    rw [degree,filter_image,card_image_of_injective _ hi,card_image_of_injective _ hi] at hi'
    exact ⟨i,by simpa only [freq,f,mem_filter,mem_univ,true_and] using hi'⟩
  · intro h
    rw [universal_iff]
    rintro ⟨I,_,_,F,r,⟨j⟩,hF,hlt⟩
    let f (S : Finset I) := fun i => decide (i ∈ S)
    have hi : Function.Injective f := by
      intro A B he
      ext i
      have := congrFun he i
      simpa [f] using this
    have hn : ∃ x ∈ F.image f, ∃ i, x i = true :=
      ⟨_,mem_image_of_mem f hF.top,j,by simp [f]⟩
    have hc : ∀ x ∈ F.image f, ∀ y ∈ F.image f, FranklProduct.join x y ∈ F.image f := by
      intro x hx y hy
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨_,hF.closed A hA B hB,?_⟩
      funext
      simp [f,FranklProduct.join]
    obtain ⟨i,he⟩ := h I _ hn hc
    rw [freq,filter_image,card_image_of_injective _ hi,card_image_of_injective _ hi] at he
    exact (hlt i).not_ge (by simpa only [degree,f,decide_eq_true_eq] using he)

theorem frankl_pair : Frankl ↔ PairCriterion := by
  rw [← frankl_iff_pair, ← boolean_iff]
  simp only [Frankl,Universal,one_mul]

theorem pair_test (hk : 0 < k) : PairCriterion ↔ ¬ ExactAt false 1 2 k :=
  frankl_pair.symm.trans (frankl_iff hk)

end Spectrum
