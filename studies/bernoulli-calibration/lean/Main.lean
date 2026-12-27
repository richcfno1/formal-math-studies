import Shortfall

/-! A common optimizer for all convex count payoffs and all shortfall
levels. A pair of interior profiles attains the stability constant. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}

def Calibrated (A : Finset ℕ) (p : VectorR) (R : Finset Line) (t : ℝ) (P : Expect) :=
  Law A P ∧ (∀ i ∈ A, margin P i = p i) ∧ Fits (A.card+2) R t (calls P)

theorem Calibrated.feasible (h : Calibrated A p R t P) :
    Feasible A p R t (calls P) :=
  ⟨⟨P,h.1,h.2.1,rfl⟩,h.2.2⟩

theorem simultaneous (g : Directed (A.card+2) R) (h : Pass (A.card+2) (book A p R) t) :
    ∃ Q, Calibrated A p R t Q ∧ calls Q = envelope A p R t ∧
    ∀ P, Calibrated A p R t P →
      (∀ f, Strong A.card f 0 → payoff P f ≤ payoff Q f) ∧
      (∀ α, 0 < α → α ≤ 1 → ∃ x y, ShortfallValue P α x ∧ ShortfallValue Q α y ∧ x ≤ y) ∧
      (∀ κ f z, 0 ≤ κ → Strong A.card f κ → (∀ j ≤ A.card, 0 ≤ z j ∧ z j ≤ 1) →
        κ * (payoff P z - payoff Q z) ≤ 2 * (payoff Q f - payoff P f)) := by
  obtain ⟨⟨⟨Q,hq,hq',he⟩,hr⟩,ht⟩ := universal g h
  refine ⟨Q,⟨hq,hq',he.symm ▸ hr⟩,he,?_⟩
  intro P hp
  have hd : calls P ≤ calls Q := by rw [he]; exact ht _ hp.feasible
  have hm := hp.feasible.valid.mean.trans (hq.valid hq').mean.symm
  refine ⟨fun _ hf => hp.1.convex_le hq hm hd hf,?_,
    fun _ _ _ hk hf hz => stability hp.1 hq hm hd hk hf hz⟩
  intro α h₀ h₁
  obtain ⟨x,hx⟩ := es_exists hp.1 h₀ h₁
  obtain ⟨y,hy⟩ := es_exists hq h₀ h₁
  exact ⟨x,y,hx,hy,es_mono hd h₀ hx hy⟩

def square (j : ℕ) : ℝ := (j:ℝ)^2

theorem square_curvature (j : ℕ) : coef square (j+1) = 2 := by
  rw [coef,slope,slope]
  unfold square
  push_cast
  ring

theorem square_strong (n : ℕ) : Strong n square 2 :=
  fun j _ => (square_curvature j).ge

theorem value_bump (a C : VectorR) (δ : ℝ) (hi : i < n) :
    value n a (fun k => C k + δ*basis i k) - value n a C = δ*a i := by
  rw [value_step a C δ hi]; ring

theorem sharp_stability (hA : 2 ≤ A.card) :
    ∃ P Q δ, 0 < δ ∧ Law A P ∧ Law A Q ∧
      (∀ i ∈ A, margin P i = half i ∧ margin Q i = half i) ∧
      calls P ≤ calls Q ∧
      payoff Q square - payoff P square = 2*δ ∧
      payoff P (basis 1) - payoff Q (basis 1) = 2*δ := by
  obtain ⟨δ,hδ,hs⟩ := slack_size A.card
  have h₀ : Small A.card δ (fun _ => 0) := ⟨rfl,rfl,fun _ => le_rfl,fun _ => hδ.le⟩
  obtain ⟨P,hp,hp',he⟩ := realize (room_valid A h₀ hδ.le hs)
  obtain ⟨Q,hq,hq',he'⟩ := realize (bump_valid hδ.le hs (show 0 < 1 by decide) hA)
  have hx (f : VectorR) : payoff Q f - payoff P f = δ*coef f 1 := by
    rw [hq.replicate f le_rfl,hp.replicate f le_rfl,he,he',add_sub_add_left_eq_sub]
    exact value_bump _ _ _ hA
  refine ⟨P,Q,δ,hδ,hp,hq,fun i hi => ⟨hp' i hi,hq' i hi⟩,?_,?_,?_⟩
  · intro k
    rw [he,he']
    exact le_add_of_nonneg_right (mul_nonneg hδ.le (by unfold basis; split <;> norm_num))
  · rw [hx,square_curvature 0,mul_comm]
  · have hb : coef (basis 1) 1 = -2 := by norm_num [coef,basis,slope]
    have hr := hx (basis 1)
    rw [hb] at hr
    linarith

theorem no_variation_improvement (hA : 2 ≤ A.card) {K : ℝ} (hk : K < 2) :
    ∃ P Q, Law A P ∧ Law A Q ∧
      (∀ i ∈ A, margin P i = half i ∧ margin Q i = half i) ∧
      calls P ≤ calls Q ∧
      K * (payoff Q square - payoff P square) <
        2 * (payoff P (basis 1) - payoff Q (basis 1)) := by
  obtain ⟨P,Q,δ,hδ,hp,hq,hm,hd,hf,hz⟩ := sharp_stability hA
  exact ⟨P,Q,hp,hq,hm,hd,by rw [hf,hz]; exact mul_lt_mul_of_pos_right hk (by positivity)⟩

/-! Small instances with complementary behavior under calibration. -/

def three (x y : ℝ) : VectorR
  | 0 => 3/2
  | 1 => x
  | 2 => y
  | _ => 0

theorem three_realize {x y : ℝ} (ha : A.card = 3) (hx : 1/2 ≤ x) (hy : 0 ≤ y)
    (hu : 2*x-y ≤ 3/2) (hv : 2*y ≤ x) : Realizes A half (three x y) := by
  have h₁ : x ≤ 1 := by linarith
  have h₂ : y ≤ 1/2 := by linarith
  have he (j : ℕ) (hj : 3 ≤ j) : three x y j = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm]
    rfl
  apply realize
  constructor
  · rw [sum_half,ha]; norm_num [three]
  · rw [ha]; exact he
  · intro j
    rcases lt_or_ge j 3 with hj|hj
    · match j with
      | 0 | 1 | 2 => norm_num [tail,three]; linarith
      | _+3 => omega
    · rw [tail,he _ hj,he _ (by omega),sub_self]
  · intro j
    rcases lt_or_ge j 3 with hj|hj
    · match j with
      | 0 | 1 | 2 => norm_num [tail,three]; linarith
      | _+3 => omega
    · rw [tail,he _ hj,he _ (by omega),sub_self]; exact zero_le_one
  · intro j
    rcases lt_or_ge j 3 with hj|hj
    · match j with
      | 0 | 1 | 2 => norm_num [tail,three]; linarith
      | _+3 => omega
    · simp only [tail,he _ hj,he (j+1) (by omega),he (j+2) (by omega),le_refl]
  · intro B hB
    rw [sum_half]
    have hj : B.card ≤ 3 := (card_le_card hB).trans ha.le
    rcases (show B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 by omega)
      with hz|hz|hz|hz <;> rw [hz] <;> norm_num [three] <;> linarith

theorem competing_caps (ha : A.card = 3) :
    Realizes A half (three (5/6) (1/6)) ∧ Realizes A half (three (2/3) (1/3)) ∧
    ∀ C, Realizes A half C → C 1 + C 2 ≤ 1 →
      C 1 ≤ 5/6 ∧ C 2 ≤ 1/3 ∧ ¬ (C 1 = 5/6 ∧ C 2 = 1/3) := by
  refine ⟨three_realize ha (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    three_realize ha (by norm_num) (by norm_num) (by norm_num) (by norm_num),?_⟩
  intro D hd hb
  have hv := realization_iff.mp hd
  have h₀ := hv.mean
  rw [sum_half,ha] at h₀
  have h₃ := hv.ends 3 ha.le
  have hu := hv.convex 0
  have hw := hv.convex 1
  norm_num [tail] at hu hw h₀
  exact ⟨by linarith,by linarith,fun ⟨_,_⟩ => by linarith⟩

theorem compatible_caps (ha : A.card = 3) :
    Realizes A half (three (7/10) (3/10)) ∧
    ∀ C, Realizes A half C → C 1 ≤ 7/10 → 2*C 2-C 1 ≤ -(1/10) →
      C ≤ three (7/10) (3/10) := by
  refine ⟨three_realize ha (by norm_num) (by norm_num) (by norm_num) (by norm_num),?_⟩
  intro D hd hu hv j
  have h := realization_iff.mp hd
  match j with
  | 0 => rw [h.mean,sum_half,ha]; norm_num [three]
  | 1 => exact hu
  | 2 => change D 2 ≤ 3/10; linarith
  | n+3 => exact (h.ends _ (by omega)).le

end Risk
