import Rigidity

/-! Sharp constants on regular hosts, and the exact real threshold on all hosts. -/

namespace Theta
open Real

/-- Test weights include all rectangle indicators. -/
def Test {V : Type} (u : V → ℝ) := ∀ x, 0 ≤ u x ∧ u x ≤ 1

def CutCoefficient (L : List ℕ) (g : ℕ) (ρ C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (W : Host V), p W = ρ →
    (∀ x, deg W x = ρ) → ∀ u v : V → ℝ, Test u → Test v →
    C * (4 * |cut W u v|) ^ (2*g) ≤ theta W (L.map fun k => 2*k) - ρ ^ (2*L.sum)

def OperatorCoefficient (L : List ℕ) (g : ℕ) (ρ C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (W : Host V), p W = ρ →
    (∀ x, deg W x = ρ) → ∀ f : V → ℝ, energy f ≤ 1 →
    C * energy (fun x => step W f x - p W * avg f) ^ g ≤
      theta W (L.map fun k => 2*k) - ρ ^ (2*L.sum)

/-- If g is a lower bound for all pair sums, the largest admissible constant
is exactly the weighted count at g. It is zero if no pair attains g. -/
theorem best_cut (L : List ℕ) (g : ℕ) (ρ C : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hL : ∀ k ∈ L, 0 < k) (hg : L.Pairwise (fun i j => g ≤ i+j)) :
    CutCoefficient L g ρ C ↔ C ≤ (pairCount g L : ℝ) * ρ ^ (2 * (L.sum - g)) := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨W, hw, hr, _, hd⟩ := regular_cut_obstruction ρ hρ hρ1 L hL g hg C h'
    exact hd.not_ge (h W hw hr corner corner corner_range corner_range)
  · intro hc V _ _ W hw hr u v hu hv
    subst ρ
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      (regular_coefficient W L hr hL g u v hu hv)

theorem best_operator (L : List ℕ) (g : ℕ) (ρ C : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hL : ∀ k ∈ L, 0 < k) (hg : L.Pairwise (fun i j => g ≤ i+j)) :
    OperatorCoefficient L g ρ C ↔ C ≤ (pairCount g L : ℝ) * ρ ^ (2 * (L.sum - g)) := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨W, f, hw, hr, hf, hd⟩ := regular_obstruction_even ρ hρ hρ1 L hL g hg C h'
    exact hd.not_ge (h W hw hr f hf.le)
  · intro hc V _ _ W hw hr f hf
    subst ρ
    exact (mul_le_mul_of_nonneg_right hc (pow_nonneg (energy_nonneg _) _)).trans
      (regular_operator_coefficient W L hr hL g f hf)

variable {V : Type} [Fintype V] [Nonempty V]

theorem cut_unit (W : Host V) (u v : V → ℝ) (hu : Test u) (hv : Test v) :
    |cut W u v| ≤ 1 := by
  have h (x : V) : |u x * (step W v x - p W * avg v)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hu x).1]
    refine product_le_one (hu x).2 (abs_nonneg _) ?_
    have h₁ : 0 ≤ step W v x := avg_nonneg fun y => mul_nonneg (W.lo x y) (hv y).1
    have h₂ : step W v x ≤ 1 :=
      (avg_mono fun y => mul_le_of_le_one_right (W.lo x y) (hv y).2).trans (deg_hi W x)
    have h₃ := mul_nonneg (p_lo W) (avg_interval v hv).1
    have h₄ := product_le_one (p_hi W) (avg_interval v hv).1 (avg_interval v hv).2
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le]
  exact ⟨(avg_const V (-1)).symm.trans_le (avg_mono fun x => (abs_le.mp (h x)).1),
    (avg_mono fun x => (abs_le.mp (h x)).2).trans_eq (avg_const V 1)⟩

theorem theta_linear (W : Host V) (a b : ℕ) (L : List ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : ∀ k ∈ L, 0 < k) (hp : 0 < p W)
    (u v : V → ℝ) (hu : Test u) (hv : Test v) :
    |cut W u v| ^ (2 * (a+b)) ≤ 4 ^ (a+b) / p W ^ (2 * L.sum) *
      (evenTheta W a b L - p W ^ (2 * (a+b+L.sum))) := by
  have ht : 0 < evenTheta W a b L :=
    lt_of_lt_of_le (by positivity) (theta_lower W a b L ha hb hL)
  have h := (theta_cut W a b L ha hb hL hp u v hu hv).trans
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht (by positivity)))
      (by positivity))
  have he : Even (2 * (a+b)) := ⟨a+b, two_mul _⟩
  rw [he.pow_abs, show 2 * (a+b+L.sum) = 2*(a+b) + 2*L.sum by omega, pow_add]
  rw [div_pow, show 2 * (a+b+L.sum) = 2*(a+b) + 2*L.sum by omega, pow_add] at h
  field_simp at h ⊢
  apply le_of_mul_le_mul_left _ (pow_pos hp (2 * (a+b)))
  rw [pow_add (p W) (2 * (a+b)) (2 * L.sum)] at h ⊢
  linarith only [h]

def Admissible (a b : ℕ) (L : List ℕ) (ρ q : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Type} [Fintype U] [Nonempty U] (W : Host U),
    p W = ρ → ∀ u v : U → ℝ, Test u → Test v →
    |cut W u v| ^ q ≤ C * (evenTheta W a b L - ρ ^ (2 * (a+b+L.sum)))

theorem theta_threshold (a b : ℕ) (L : List ℕ) (ρ q : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hb : 0 < b) (hL : ∀ k ∈ L, 0 < k)
    (hg : (a :: b :: L).Pairwise (fun i j => a + b ≤ i + j)) :
    Admissible a b L ρ q ↔ ((2 * (a+b) : ℕ) : ℝ) ≤ q := by
  constructor
  · rintro ⟨C, hc, h⟩
    by_contra! hq
    let M := (a :: b :: L).map fun k => 2 * k
    have hm : ∀ k ∈ M, 0 < k := by
      have hk : ∀ k ∈ a :: b :: L, 0 < k :=
        List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, hL⟩⟩
      exact List.forall_mem_map.mpr fun j hj => Nat.mul_pos (by decide) (hk j hj)
    have hg' : M.Pairwise (fun i j => 2 * (a+b) ≤ i+j) := by
      apply List.pairwise_map.mpr
      exact hg.imp (by intro i j hij; omega)
    obtain ⟨W, hw, _, hd⟩ := theta_sharp ρ hρ hρ1 M hm _ hg' q C hq hc
    have hsum : M.sum = 2 * (a+b+L.sum) := by
      simpa only [M, List.map_id_fun, id_eq, List.sum_cons, Nat.add_assoc] using
        List.sum_map_mul_left (a :: b :: L) id 2
    rw [hsum, hw] at hd
    exact hd.not_ge (h W hw corner corner corner_range corner_range)
  · intro hq
    refine ⟨4 ^ (a+b) / ρ ^ (2*L.sum), by positivity, ?_⟩
    intro U _ _ W hw u v hu hv
    subst ρ
    refine le_trans ?_ (theta_linear W a b L ha hb hL hρ u v hu hv)
    rcases (abs_nonneg (cut W u v)).eq_or_lt with he | he
    · have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
      rw [← he, Real.zero_rpow hq'.ne', zero_pow (by omega)]
    · simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_ge he (cut_unit W u v hu hv) hq

end Theta
