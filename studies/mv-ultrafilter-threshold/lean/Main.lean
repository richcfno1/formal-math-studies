import Critical
import Carry

/-!
# The quarter threshold in powers of the standard MV-chain

The general obstruction lives on three disjoint Boolean cells.
Its sharp two-parameter boundary is realized on a full real cube.
-/

noncomputable section
namespace MVRepair
open Set Filter

variable {I : Type*} {f : Rule I} {e d : ℝ}

theorem track_or_partition (h : Approx f d) (hs : Split f e) (he : e+d < 1)
    (hr : e < 1/2) : (∃ U, Tracks f U) ↔ ¬Triple f e := by
  constructor
  · rintro ⟨U,hu⟩ ht
    exact obstruction hr ht hu
  exact extract h hs he hr

theorem critical_partition (h : Approx f d) (hs : Split f e) (he : 0 < e)
    (hc : 3*e+d = 1) (hn : ¬∃ U, Tracks f U) :
    ∃ A B C : Set I, A ∪ B ∪ C = univ ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      f (mark A) = e ∧ f (mark B) = e ∧ f (mark C) = e := by
  have ht : Triple f e := by
    by_contra hu
    exact hn (extract h hs (by linarith) (by linarith [h.1]) hu)
  obtain ⟨A,B,C,heq,hab,hac,hbc,ha,hb,hc'⟩ := ht
  have hh : C = (A ∪ B)ᶜ := by
    ext i
    constructor
    · intro hi hi'
      exact hi'.elim (fun x => disjoint_left.mp hac x hi) (fun y => disjoint_left.mp hbc y hi)
    · intro hi
      have hu : i ∈ A ∪ B ∪ C := by rw [heq]; trivial
      exact hu.resolve_left hi
  have hg : f (mark C) = 1 - f (mark (A ∪ B)) := by rw [hh,complement h]
  refine ⟨A,B,C,heq,hab,hac,hbc,?_⟩
  have hk := union_bound h A B
  exact ⟨by linarith,by linarith,by linarith⟩

theorem gap_of_mismatch (h : Approx f d) (hd : d < 1/2) {U V : Ultrafilter I}
    (hu : Tracks f U) (hne : V ≠ U) : ∃ x, Good x ∧ 1-d ≤ |f x - value V x| := by
  have hn : ¬∀ A, A ∈ U ↔ A ∈ V := fun hm => hne (Ultrafilter.ext hm).symm
  obtain ⟨A,hA⟩ := not_forall.mp hn
  refine ⟨mark A,good_mark A,?_⟩
  by_cases ha : A ∈ U
  · have hv : A ∉ V := fun hv => hA (iff_of_true ha hv)
    rw [eval_loses hv,sub_zero]
    apply le_trans _ (le_abs_self _)
    rcases binary_split h A with hk|hk <;> linarith [(hu A).mp ha]
  have hv : A ∈ V := by by_contra hm; exact hA (iff_of_false ha hm)
  have hb : ¬1/2 < f (mark A) := fun hm => ha ((hu A).mpr hm)
  rw [eval_wins hv]
  apply le_trans _ (neg_le_abs _)
  rcases binary_split h A with hk|hk <;> linarith

theorem quarter (h : Approx f d) (hd : d < 1/4) :
    ∃ U, Tracks f U ∧ Close f (value U) (2*d) ∧
      ∀ g : Rule I, Approx g 0 →
        (∀ x, Good x → g x = value U x) ∨ ∃ x, Good x ∧ 1-d ≤ |f x-g x| := by
  obtain ⟨U,hu⟩ := subcritical h (binary_split h) h.1 (by linarith)
  refine ⟨U,hu,doubled_repair h hd hu,?_⟩
  intro g hg
  obtain ⟨V,hv,_⟩ := exact_representation hg
  by_cases he : V = U
  · exact Or.inl (he ▸ hv)
  obtain ⟨x,hx,hf⟩ := gap_of_mismatch h (by linarith) hu he
  exact Or.inr ⟨x,hx,by rw [hv x hx]; exact hf⟩

theorem unique_repair (h : Approx f d) (hd : d < 1/4) :
    ∃! U, Close f (value U) (2*d) := by
  obtain ⟨U,hu,hc,_⟩ := quarter h hd
  refine ⟨U,hc,?_⟩
  intro V hv
  by_contra hn
  obtain ⟨x,hx,hf⟩ := gap_of_mismatch h (by linarith) hu hn
  linarith [hv x hx]

theorem panel_distance (he : 0 ≤ e) (hk : e ≤ 1/4) (g : Rule Trio) (hg : Approx g 0) :
    ∃ x, Good x ∧ 1-e ≤ |panel e x - g x| := by
  obtain ⟨U,hu,_⟩ := exact_representation hg
  by_contra! hn
  have htr : Tracks (panel e) U := by
    intro A
    have hm := hn (mark A) (good_mark A)
    rw [hu _ (good_mark _)] at hm
    by_cases ha : A ∈ U
    · rw [eval_wins ha] at hm
      refine iff_of_true ha ?_
      rcases panel_split he A with hl|hl <;> linarith [(abs_lt.mp hm).1]
    rw [eval_loses ha] at hm
    refine iff_of_false ha ?_
    rcases panel_split he A with hl|hl <;> linarith [(abs_lt.mp hm).2]
  exact obstruction (by linarith : e < 1/2) (panel_triple e) htr

theorem sharp_boundary (he : 0 ≤ e) (hk : e ≤ 1/4) :
    ∃ F : Rule Trio, Approx F (1-3*e) ∧ Split F e ∧ (¬∃ U, Tracks F U) ∧
      ∀ g, Approx g 0 → ∃ x, Good x ∧ 1-e ≤ |F x-g x| := by
  refine ⟨panel e,panel_approx he hk,panel_split he,?_,panel_distance he hk⟩
  rintro ⟨U,hu⟩
  exact obstruction (by linarith : e < 1/2) (panel_triple e) hu

theorem sharp_quarter :
    ∃ F : Rule Trio, Approx F (1/4) ∧ ∀ g, Approx g 0 → ∃ x, Good x ∧ 3/4 ≤ |F x-g x| := by
  obtain ⟨F,hf,_,_,hg⟩ := sharp_boundary (e := 1/4) (by norm_num) (by norm_num)
  norm_num at hf hg
  exact ⟨F,hf,hg⟩

theorem product_repair {J : Type*} (F : Vote I → Vote J)
    (h : ∀ j, Approx (fun x => F x j) d) (hd : d < 1/4) :
    ∃! U : J → Ultrafilter I, ∀ x, Good x → ∀ j, |F x j - value (U j) x| ≤ 2*d := by
  choose U hU using fun j => (unique_repair (h j) hd).exists
  refine ⟨U,fun x hx j => hU j x hx,?_⟩
  intro V hv
  funext j
  exact (unique_repair (h j) hd).unique (fun x hx => hv x hx j) (hU j)

end MVRepair
