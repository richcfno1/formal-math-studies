import Lower
import Bound
import Mathlib.NumberTheory.Bertrand

namespace Permutations

/-- Use the least k with p ≤ N^k. The estimate is uniform once p > N^K. -/
theorem power_budget {g K p : ℕ} (hk : g*N ≤ 2^K) (hp : N^K < p) :
    ∃ k : ℕ, p ≤ N^k ∧ g * (804^k)^2 ≤ p := by
  have ex : ∃ k : ℕ, p ≤ N^k :=
    ⟨p,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)⟩
  let k := Nat.find ex
  have pk : p ≤ N^k := Nat.find_spec ex
  have lt : K < k := by
    by_contra! h
    exact hp.not_ge (pk.trans (Nat.pow_le_pow_right (by decide) h))
  have low : N^(k-1) < p := lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  refine ⟨k,pk,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by decide)
  calc
    _ = (g*N) * (804^2)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]; ring
    _ ≤ 2^k * (804^2)^k := Nat.mul_le_mul_right _
      (hk.trans (Nat.pow_le_pow_right (by decide) lt.le))
    _ = (2*804^2)^k := (mul_pow _ _ k).symm
    _ ≤ N^k := Nat.pow_le_pow_left (by decide) _
    _ = N^(k-1) * N := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    _ ≤ p*N := Nat.mul_le_mul_right _ low.le

theorem eventual_budget {g K p : ℕ} (hk : g*N ≤ 2^K) (hp : N^K < p)
    (prime : Nat.Prime p) (h2 : 2 < p) {n : ℕ} (hn : n ≤ p^3) :
    ∃ q : Perm n → ℝ, Probability q ∧ (g : ℝ)*expected q ≤ (4*g+1 : ℝ)*p := by
  obtain ⟨k,le,b⟩ := power_budget hk hp
  obtain ⟨q,hq,u⟩ := finite_bound prime h2 le hn
  have e : g * (4*p + (804^k)^2) ≤ (4*g+1)*p := by
    rw [mul_add,add_mul,one_mul]
    exact Nat.add_le_add (le_of_eq (by ring)) b
  refine ⟨q,hq,(mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans ?_⟩
  exact_mod_cast e

theorem prime_cube_upper (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ p > M, Nat.Prime p →
      ∃ q : Perm (p^3) → ℝ, Probability q ∧ expected q ≤ (4+ε)*p := by
  obtain ⟨g,hg⟩ := exists_nat_gt (1/ε)
  have pos : (0 : ℝ) < g := lt_trans (by positivity) hg
  have bound : 1 < (g : ℝ)*ε := (div_lt_iff₀ he).mp hg
  refine ⟨N^(g*N) + 2,?_⟩
  intro p hp prime
  obtain ⟨q,hq,u⟩ := eventual_budget (g := g) Nat.lt_two_pow_self.le
    (show N^(g*N) < p by omega) prime (by omega) (le_refl (p^3))
  refine ⟨q,hq,?_⟩
  apply le_of_mul_le_mul_left _ pos
  refine u.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem bertrand_cube (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, Nat.Prime p ∧ n ≤ p^3 ∧ p^3 ≤ 64*n := by
  have ex : ∃ t : ℕ, n ≤ t^3 := ⟨n,Nat.le_self_pow (by decide) _⟩
  let t := Nat.find ex
  have ht : n ≤ t^3 := Nat.find_spec ex
  have ne : t ≠ 0 := by
    intro e
    rw [e] at ht
    norm_num at ht
    omega
  have hprev : (t-1)^3 < n := lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
  obtain ⟨p,hp,hpt,hpt'⟩ := Nat.exists_prime_lt_and_le_two_mul t ne
  refine ⟨p,hp,ht.trans (Nat.pow_le_pow_left hpt.le _),?_⟩
  by_cases small : t = 1
  · have : p ≤ 2 := by omega
    exact (Nat.pow_le_pow_left this 3).trans (by omega)
  calc
    _ ≤ (4*(t-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 64*(t-1)^3 := by rw [mul_pow]; norm_num
    _ ≤ 64*n := Nat.mul_le_mul_left _ hprev.le

/-- A constant-factor bound on every sufficiently large symmetric group. -/
theorem cube_root_order :
    ∃ M : ℕ, ∀ n > M,
      (∀ q : Perm n → ℝ, Probability q → (n : ℝ) ≤ (expected q)^3) ∧
      ∃ q : Perm n → ℝ, Probability q ∧ (expected q)^3 ≤ 8000 * (n : ℝ) := by
  let L := N^21
  have hl : 2 ≤ L := by unfold L; decide
  refine ⟨L^3,?_⟩
  intro n hn
  obtain ⟨p,prime,le,up⟩ := bertrand_cube n (by omega)
  have lt : L < p := by
    by_contra! h
    exact hn.not_ge (le.trans (Nat.pow_le_pow_left h _))
  obtain ⟨q,hq,b⟩ := eventual_budget (g := 1) (K := 21) (by decide) lt prime (by omega) le
  have e : expected q ≤ 5 * (p : ℝ) := by norm_num at b; exact b
  have nn : 0 ≤ expected q := by
    unfold expected
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hq.1 _) (hq.1 _)) (Nat.cast_nonneg _)
  refine ⟨fun _ h => lower h,q,hq,(pow_le_pow_left₀ nn e 3).trans ?_⟩
  have hu : (p : ℝ)^3 ≤ 64 * n := by exact_mod_cast up
  rw [mul_pow]
  linarith

end Permutations
