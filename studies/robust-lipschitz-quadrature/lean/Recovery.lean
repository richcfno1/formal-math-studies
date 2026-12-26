import Envelope

/-!
# From sparse corruption to an erasure maximum

The decoder is an arbitrary real-valued function of the visible erasures
and the reported numbers. A one-sided variational formula attains the radius.
-/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n]
abbrev Data (n : ℕ) := ZMod n → ℝ
abbrev Decoder (n : ℕ) := Finset (ZMod n) → Data n → ℝ

def Reads (s : ℕ) (η : ℝ) (E : Finset (ZMod n)) (y : Data n) (f : Signal n) : Prop :=
  ∃ B : Finset (ZMod n), B.card ≤ s ∧ ∀ i ∉ E ∪ B, |f i 0 - y i| ≤ η

def Guarantee (g : Data n) (s e : ℕ) (η : ℝ) (A : Decoder n) (R : ℝ) : Prop :=
  ∀ E : Finset (ZMod n), E.card ≤ e → ∀ y f, Model g f → Reads s η E y f →
    |area g f - A E y| ≤ R

def masks (n : ℕ) [NeZero n] (d : ℕ) : Finset (Finset (ZMod n)) :=
  univ.filter fun D => D.card ≤ d

theorem masks_nonempty (n : ℕ) [NeZero n] (d : ℕ) : (masks n d).Nonempty :=
  ⟨∅, by simp [masks]⟩

def worst (g : Data n) (d : ℕ) := (masks n d).sup' (masks_nonempty n d) (loss g)

def radius (g : Data n) (s e : ℕ) (η : ℝ) := η + worst g (2*s+e) / 4

def below (g : Data n) (s : ℕ) (η : ℝ) (E : Finset (ZMod n)) (y : Data n) : Set ℝ :=
  {a | ∃ (f : Signal n) (B : Finset (ZMod n)), Model g f ∧ B.card ≤ s ∧
    (∀ i ∉ E ∪ B, f i 0 ≤ y i + η) ∧ a = area g f}

def recover (g : Data n) (s e : ℕ) (η : ℝ) : Decoder n :=
  fun E y => sSup (below g s η E y) - radius g s e η

variable {g : Data n} {D E : Finset (ZMod n)} {s e d : ℕ} {η R : ℝ} {A : Decoder n}

theorem loss_le (g : Data n) (hc : D.card ≤ d) : loss g D ≤ worst g d :=
  le_sup' (loss g) (by simpa [masks] using hc : D ∈ masks n d)

theorem worst_le (h : ∀ D : Finset (ZMod n), D.card ≤ d → loss g D ≤ R) :
    worst g d ≤ R :=
  sup'_le _ _ fun _ hD => h _ (mem_filter.mp hD).2

theorem worst_witness (g : Data n) (d : ℕ) : ∃ D, D.card ≤ d ∧ worst g d = loss g D := by
  obtain ⟨D, hD, he⟩ := exists_mem_eq_sup' (masks_nonempty n d) (loss g)
  exact ⟨D, (mem_filter.mp hD).2, he⟩

omit [NeZero n] in
theorem model_constant (g : Data n) (t : ℝ) : Model g (fun _ _ => t) :=
  ⟨fun _ => continuous_const, fun _ => rfl, fun _ _ _ _ _ => by rw [sub_self]; exact abs_nonneg _⟩

theorem area_constant (hg : Mesh g) (t : ℝ) : area g (fun _ _ => t) = t := by
  simp only [area, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← sum_mul, hg.2, one_mul]

theorem below_exists (g : Data n) (s : ℕ) (η : ℝ) (E : Finset (ZMod n)) (y : Data n) :
    (below g s η E y).Nonempty := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image y univ_nonempty
  exact ⟨_, _, ∅, model_constant g (y j+η), by simp, fun i _ =>
    add_le_add_left (hj i (mem_univ _)) _, rfl⟩

theorem below_bounded (hg : Mesh g) (hd : 2*s+e < n) (hE : E.card ≤ e)
    (η : ℝ) (y : Data n) : BddAbove (below g s η E y) := by
  obtain ⟨j, _, hj⟩ := univ.exists_max_image y univ_nonempty
  refine ⟨y j + η + worst g (2*s+e) / 2, ?_⟩
  rintro _ ⟨f, B, hf, hB, hy, rfl⟩
  have hc : (E ∪ B).card ≤ 2*s+e := (card_union_le _ _).trans (by omega)
  have h := compare hg hf (model_constant g 0) (proper hd hc) (c := y j + η)
    (fun i hi => by rw [sub_zero]; exact (hy i hi).trans (by linarith [hj i (mem_univ _)]))
  rw [area_constant hg] at h
  linarith only [h, loss_le g hc]

theorem directed (hg : Mesh g) (hd : 2*s+e < n) (hE : E.card ≤ e) (η : ℝ)
    (y z : Data n) (c : ℝ) (h : ∀ i ∉ E, y i ≤ z i + c) :
    recover g s e η E y ≤ recover g s e η E z + c := by
  have hb := below_bounded hg hd hE η z
  have hu : sSup (below g s η E y) ≤ sSup (below g s η E z) + c := by
    refine csSup_le (below_exists _ _ _ _ _) ?_
    rintro _ ⟨f, B, hf, hB, hy, rfl⟩
    have hm : area g (raise f (-c)) ∈ below g s η E z := by
      refine ⟨_, B, model_raise hf _, hB, ?_, rfl⟩
      intro i hi
      have hi' : i ∉ E := fun a => hi (mem_union_left _ a)
      unfold raise
      linarith only [hy i hi, h i hi']
    have ht := le_csSup hb hm
    rw [area_raise hg hf] at ht
    linarith
  unfold recover
  linarith

theorem recover_upper (hg : Mesh g) (hd : 2*s+e < n) (η : ℝ) :
    Guarantee g s e η (recover g s e η) (radius g s e η) := by
  intro E hE y f hf hr
  obtain ⟨B,hB,hy⟩ := hr
  have hl := le_csSup (below_bounded hg hd hE η y)
    (show area g f ∈ below g s η E y from ⟨f,B,hf,hB,
      fun i hi => by linarith only [(abs_le.mp (hy i hi)).2],rfl⟩)
  have hu : sSup (below g s η E y) ≤ area g f + 2 * radius g s e η := by
    refine csSup_le (below_exists _ _ _ _ _) ?_
    rintro _ ⟨z,C,hz,hC,hz',rfl⟩
    have hc : (E ∪ B ∪ C).card ≤ 2*s+e :=
      (card_union_le _ _).trans (by have := card_union_le E B; omega)
    have he := compare hg hz hf (proper hd hc) (c := 2*η) (by
      intro i hi
      simp only [mem_union, not_or] at hi
      have h₁ := (abs_le.mp (hy i (by simp [hi.1.1, hi.1.2]))).1
      have h₂ := hz' i (by simp [hi.1.1, hi.2])
      linarith)
    unfold radius
    linarith only [he, loss_le g hc]
  unfold recover
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Robust
