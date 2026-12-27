import Envelope

/-! In a limit of Gaussian rules the order can initially be only weak.
Full rank excludes collapsed supports, zero weights and boundary nodes. -/

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {L U : ℝ} {m : ℕ → ℝ} {x a b : Fin n → ℝ}

def sample (x : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := value v (x i)
  map_add' v w := by ext; simp [value, add_mul, sum_add_distrib]
  map_smul' r v := by ext; simp [value, mul_assoc, mul_sum]

/-- Every vector of values can be interpolated, even though the input nodes
were not assumed distinct. -/
theorem sample_surjective (h : Gram m x a) (hp : PD n m) :
    Function.Surjective (sample x) := by
  apply LinearMap.surjective_of_injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  have ht := hp v hne
  have hz (i : Fin n) : value v (x i) = 0 := congrFun hv i
  rw [gram_eval h] at ht
  simp [hz] at ht

theorem gram_delta (h : Gram m x a) {v : Fin n → ℝ} {i : Fin n}
    (hv : sample x v = Pi.single i 1) : form m v = a i := by
  rw [gram_eval h, sum_eq_single i]
  · have ht : value v (x i) = 1 := by
      change sample x v i = 1
      rw [hv, Pi.single_eq_same]
    rw [ht, one_pow, mul_one]
  · intro j _ hji
    have ht : value v (x j) = 0 := by
      change sample x v j = 0
      rw [hv, Pi.single_eq_of_ne hji]
    rw [ht, zero_pow (by decide), mul_zero]
  · simp

theorem gram_rigidity (h : Gram m x a) (hp : PD n m) :
    Function.Injective x ∧ ∀ i, 0 < a i := by
  constructor
  · intro i j hij
    obtain ⟨v, hv⟩ := sample_surjective h hp (Pi.single i 1)
    by_contra hne
    have he : sample x v i = sample x v j := congrArg (value v) hij
    rw [hv, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at he
    exact one_ne_zero he
  · intro i
    obtain ⟨v, hv⟩ := sample_surjective h hp (Pi.single i 1)
    rw [← gram_delta h hv]
    apply hp
    intro he
    rw [he, map_zero] at hv
    have ht := congrFun hv i
    rw [Pi.zero_apply, Pi.single_eq_same] at ht
    exact zero_ne_one ht

theorem masses_unique (h : Rule L U m x a) (g : Rule L U m x b) : a = b := by
  have ha : Gram m x a := fun _ _ => h.exactness _ (by omega)
  have hb : Gram m x b := fun _ _ => g.exactness _ (by omega)
  funext i
  obtain ⟨v, hv⟩ := sample_surjective ha (gram_pd ha h.mono.injective h.mass) (Pi.single i 1)
  exact (gram_delta ha hv).symm.trans (gram_delta hb hv)

/-- When both forms are positive, exactness and weak order alone suffice.
Neither nonnegative masses nor support bounds are imposed. -/
theorem rule_of_weak (hLU : L < U) (hp : PD n (lower L m) ∧ PD n (upper U m))
    (ho : Monotone x) (he : ∀ k : ℕ, k < 2*n → m k = ∑ i, a i * x i ^ k) :
    Rule L U m x a := by
  have h₁ := lower_gram_exact L he
  have h₂ := upper_gram_exact U he
  obtain ⟨hi, hl⟩ := gram_rigidity h₁ hp.1
  have hu := (gram_rigidity h₂ hp.2).2
  have ha (i : Fin n) : 0 < a i := by
    apply (mul_pos_iff_of_pos_left (sub_pos.mpr hLU)).mp
    linarith only [hl i, hu i]
  exact ⟨ho.strictMono_of_injective hi,
    fun i => sub_pos.mp ((mul_pos_iff_of_pos_right (ha i)).mp (hl i)),
    fun i => sub_pos.mp ((mul_pos_iff_of_pos_right (ha i)).mp (hu i)), ha, he⟩

end Prony
