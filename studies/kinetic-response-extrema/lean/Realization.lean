import Production

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]
variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel} {t : ℝ}

def spread (i : I) (x : ℝ) (j : I) : ℝ :=
  if j = i then x else (1 - x) / (Fintype.card I - 1 : ℝ)

theorem count_aux (i : I) (hn : 2 ≤ Fintype.card I) :
    0 < (Fintype.card I - 1 : ℝ) ∧
    (((univ : Finset I).erase i).card : ℝ) = (Fintype.card I - 1 : ℝ) := by
  have hh : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hn
  refine ⟨by linarith, ?_⟩
  rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega), Nat.cast_one]

theorem spread_prob (i : I) (hn : 2 ≤ Fintype.card I) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    prob (spread i x) := by
  obtain ⟨hc, he⟩ := count_aux i hn
  constructor
  · intro j
    unfold spread
    split
    · exact hx
    · exact div_pos (sub_pos.mpr hx') hc
  · rw [← add_sum_erase _ _ (mem_univ i)]
    have hr : (∑ j ∈ univ.erase i, spread i x j) =
        ∑ _j ∈ (univ : Finset I).erase i, (1 - x) / (Fintype.card I - 1 : ℝ) :=
      sum_congr rfl fun _ hj => by rw [spread, ite_eq_right (mem_erase.mp hj).1]
    rw [hr, sum_const, nsmul_eq_mul, he, mul_div_cancel₀ _ hc.ne', spread, ite_eq_left rfl]
    ring

theorem spread_kl (i : I) (hn : 2 ≤ Fintype.card I) (x y : ℝ) :
    kl (spread i x) (spread i y) = binary x y := by
  obtain ⟨hc, he⟩ := count_aux i hn
  rw [kl, ← add_sum_erase _ _ (mem_univ i)]
  have hr : (∑ j ∈ univ.erase i, spread i x j * log (spread i x j / spread i y j)) =
      ∑ _j ∈ (univ : Finset I).erase i,
        (1 - x) / (Fintype.card I - 1 : ℝ) * log ((1 - x) / (1 - y)) := by
    refine sum_congr rfl fun _ hj => ?_
    rw [spread, spread, ite_eq_right (mem_erase.mp hj).1, ite_eq_right (mem_erase.mp hj).1,
      div_div_div_cancel_right₀ hc.ne']
  rw [hr, sum_const, nsmul_eq_mul, he, ← mul_assoc, mul_div_cancel₀ _ hc.ne',
    spread, spread, ite_eq_left rfl, ite_eq_left rfl, binary]

theorem realize_kl (hn : 2 ≤ Fintype.card I) {A B : ℝ}
    (h : (A = 0 ∧ B = 0) ∨ (0 < A ∧ 0 < B)) :
    ∃ P Q : I → ℝ, prob P ∧ prob Q ∧ kl P Q = A ∧ kl Q P = B := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  rcases h with ⟨rfl, rfl⟩|⟨ha,hb⟩
  · have hp := spread_prob i hn (x := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨_, _, hp, hp, kl_self _, kl_self _⟩
  · obtain ⟨p,q,hp,h,hq,ha',hb'⟩ := binary_realization ha hb
    exact ⟨_, _, spread_prob i hn hp (h.trans hq), spread_prob i hn (hp.trans h) hq,
      (spread_kl i hn _ _).trans ha', (spread_kl i hn _ _).trans hb'⟩


def excessLine (s : Setup I) (U V t : ℝ) :=
  floorCost s t + U + t * V

def feasible (s : Setup I) (U V : ℝ) :=
  (U = 0 ∧ V = 0) ∨ (0 < U ∧ s.lo * U < V ∧ V < s.hi * U)

omit [Fintype I] in
theorem curve_line (s : Setup I) (A B t : ℝ) :
    curve s A B t = excessLine s (s.cap * (A + B)) (s.cap * (s.hi * A + s.lo * B)) t := by
  unfold curve excessLine high low
  ring

omit [Fintype I] in
theorem line_region (s : Setup I) {U V : ℝ} :
    feasible s U V ↔
    ∃ A B : ℝ, ((A = 0 ∧ B = 0) ∨ (0 < A ∧ 0 < B)) ∧ U = s.cap * (A + B) ∧
      V = s.cap * (s.hi * A + s.lo * B) := by
  have hk := s.pos
  have hh := sub_pos.mpr s.gap
  constructor
  · rintro (⟨rfl,rfl⟩|⟨_,hl,hu⟩)
    · exact ⟨0,0, Or.inl ⟨rfl,rfl⟩, by ring, by ring⟩
    · refine ⟨(V - s.lo * U) / (s.cap * (s.hi - s.lo)),
        (s.hi * U - V) / (s.cap * (s.hi - s.lo)), Or.inr
        ⟨div_pos (sub_pos.mpr hl) (mul_pos hk hh), div_pos (sub_pos.mpr hu) (mul_pos hk hh)⟩,
        ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨A,B,hab,rfl,rfl⟩
    rcases hab with ⟨rfl,rfl⟩|⟨ha,hb⟩
    · exact Or.inl ⟨by ring, by ring⟩
    · exact Or.inr ⟨mul_pos hk (add_pos ha hb),
        by linarith only [mul_pos hk (mul_pos hh ha)],
        by linarith only [mul_pos hk (mul_pos hh hb)]⟩

theorem cost_necessary (h : Fits s W) :
    ∃ U V, feasible s U V ∧ ∀ t, 0 ≤ t → cost s W t = excessLine s U V t := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := parametrization.mp h
  exact ⟨_, _, (line_region s).mpr ⟨_,_,kl_range_forward hp hq, rfl, rfl⟩,
    fun t ht => (production_identity s hp hq ht).trans (curve_line s _ _ t)⟩

theorem cost_sufficient (hn : 2 ≤ Fintype.card I) {U V : ℝ} (h : feasible s U V) :
    ∃ W, Fits s W ∧ ∀ t, 0 ≤ t → cost s W t = excessLine s U V t := by
  obtain ⟨A,B,hab,rfl,rfl⟩ := (line_region s).mp h
  obtain ⟨P,Q,hp,hq,rfl,rfl⟩ := realize_kl hn hab
  exact ⟨_, build_fits s hp hq,
    fun t ht => (production_identity s hp hq ht).trans (curve_line s _ _ t)⟩

theorem full_range (p : Levels I) (s : Setup I) (hn : 2 ≤ Fintype.card I) (R : ℝ → ℝ) :
    (∃ W, Fits s W ∧ ∀ t, 0 ≤ t → production p s W t = R t) ↔
    (∃ U V, feasible s U V ∧ ∀ t, 0 ≤ t → excessLine s U V t / normZ p s t = R t) := by
  constructor
  · rintro ⟨W,hW,hR⟩
    obtain ⟨U,V,h,hc⟩ := cost_necessary hW
    exact ⟨U,V,h, fun t ht => by rw [← hc t ht]; exact hR t ht⟩
  · rintro ⟨U,V,h,hR⟩
    obtain ⟨W,hW,hc⟩ := cost_sufficient hn h
    exact ⟨W,hW, fun t ht => by rw [production, hc t ht, hR t ht]⟩

end Kinetic
