import Moments

/-!
The independent choices are coupled across *all* supported tours.
The contribution of each map obtained by one redirect can be charged
only once, even when some entries of the matrix vanish.
-/
namespace Kemeny
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {f : V → V}

def supported (P : V → V → ℝ) : Finset (V → V) :=
  univ.filter fun f => Tour f ∧ 0 < wt P f

theorem mem_supported : f ∈ supported P ↔ Tour f ∧ 0 < wt P f := by
  simp [supported]

theorem step_pos (hp : Law P) (hf : f ∈ supported P) (i : V) : 0 < P i (f i) :=
  (hp.1 _ _).lt_of_ne fun h => (mem_supported.mp hf).2.ne'
    (prod_eq_zero (mem_univ i) h.symm)

theorem cost_tour (hf : Tour f) (x : ℝ) :
    cost x f = -(Fintype.card V * x) := by
  unfold cost
  by_cases hv : Nonempty V
  · rw [pairs_eq (show (roots f).Nonempty by rw [show roots f = univ from hf]; exact univ_nonempty),
      show roots f = univ from hf, card_univ]
    ring
  · let _ := not_nonempty_iff.mp hv
    simp [pairs, show roots f = univ from hf]

theorem outside_bound (hp : Law P) (h : f ∉ supported P) (x : ℝ) :
    (1 - x) * (wt P f * (roots f).card) ≤ wt P f * cost x f := by
  by_cases ht : Tour f
  · have hz : wt P f = 0 := le_antisymm
      (le_of_not_gt fun he => h (mem_supported.mpr ⟨ht, he⟩)) (wt_nonneg hp _)
    simp [hz]
  rw [mul_left_comm, mul_comm (1 - x)]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp _)
  refine le_trans ?_ (cost_bound _ _)
  have hr : ((roots f).card : ℝ) + 1 ≤ Fintype.card V := by
    exact_mod_cast (card_lt_iff_ne_univ _).mpr ht
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem supported_nonempty (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) :
    (supported P).Nonempty := by
  by_contra h
  have ha : 0 < (1 - excess P) * oneMass P := mul_pos (sub_pos.mpr hx) hd
  rw [oneMass, mul_sum] at ha
  exact (lt_irrefl (0 : ℝ)) (ha.trans_le ((sum_le_sum fun f _ =>
    outside_bound hp (fun hf => h ⟨f, hf⟩) (excess P)).trans_eq (total_cost hd)))

/-- The total cost off the tours is exactly paid for by the supported tours. -/
theorem balance (hd : 0 < oneMass P) :
    ∑ g ∈ (supported P)ᶜ, wt P g * cost (excess P) g =
      ∑ f ∈ supported P, wt P f * (Fintype.card V * excess P) := by
  have h := sum_add_sum_compl (supported P) fun g => wt P g * cost (excess P) g
  rw [total_cost hd] at h
  have e : ∑ g ∈ supported P, wt P g * cost (excess P) g =
      - ∑ f ∈ supported P, wt P f * (Fintype.card V * excess P) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun f hf => by rw [cost_tour (mem_supported.mp hf).1, mul_neg]
  rw [e] at h
  exact neg_add_eq_zero.mp h |>.symm

/-- One-row images form a disjoint subfamily outside the supported tours. -/
theorem redirect_sum (P : V → V → ℝ) (C : (V → V) → ℝ)
    (hC : ∀ g ∉ supported P, 0 ≤ C g) :
    ∑ f ∈ supported P, ∑ i, ∑ j ∈ univ.erase (f i), C (change f i j) ≤
      ∑ g ∈ (supported P)ᶜ, C g := by
  let s : Finset (Σ _ : V → V, Σ _ : V, V) :=
    (supported P).sigma fun f => univ.sigma fun i => univ.erase (f i)
  let edit : (Σ _ : V → V, Σ _ : V, V) → (V → V) :=
    fun a => change a.1 a.2.1 a.2.2
  have hs (f : V → V) (i j : V) : (⟨f, i, j⟩ : Σ _ : V → V, Σ _ : V, V) ∈ s ↔
      (Tour f ∧ 0 < wt P f) ∧ j ≠ f i := by simp [s, mem_supported]
  have hinj : Set.InjOn edit (s : Set (Σ _ : V → V, Σ _ : V, V)) := by
    rintro ⟨f, i, j⟩ ha ⟨g, k, l⟩ hb he
    obtain ⟨⟨hf, _⟩, hj⟩ := (hs f i j).mp ha
    obtain ⟨⟨hg, _⟩, hl⟩ := (hs g k l).mp hb
    obtain ⟨rfl, rfl, rfl⟩ := change_inj hf hg hj hl he
    rfl
  have hsub : s.image edit ⊆ (supported P)ᶜ := by
    intro g hg
    obtain ⟨⟨f, i, j⟩, ha, rfl⟩ := mem_image.mp hg
    obtain ⟨⟨hf, _⟩, hj⟩ := (hs f i j).mp ha
    refine mem_compl.mpr fun h => ?_
    exact (card_lt_iff_ne_univ _).mp (change_bounds hf i j hj).2 (mem_supported.mp h).1
  have h := sum_le_sum_of_subset_of_nonneg (f := C) hsub fun g hg _ =>
    hC g (mem_compl.mp hg)
  rw [sum_image hinj] at h
  simpa only [s, edit, sum_sigma] using h

/-- Select one supported tour with a simultaneous bound on all its redirects. -/
theorem select_tour (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) :
    ∃ f ∈ supported P, ∑ i, ∑ j ∈ univ.erase (f i),
      wt P (change f i j) * cost (excess P) (change f i j) ≤
        wt P f * (Fintype.card V * excess P) := by
  have h := redirect_sum P (fun g => wt P g * cost (excess P) g) fun g hg =>
    le_trans (mul_nonneg (sub_nonneg.mpr hx.le)
      (mul_nonneg (wt_nonneg hp g) (Nat.cast_nonneg _))) (outside_bound hp hg _)
  rw [balance hd] at h
  by_contra! hbad
  exact (not_lt.mpr h) (sum_lt_sum_of_nonempty (supported_nonempty hp hd hx) hbad)

end
end Kemeny
