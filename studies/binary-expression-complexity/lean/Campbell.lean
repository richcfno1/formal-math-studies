import Density

noncomputable section
namespace Campbell
open scoped Classical


open Filter Topology

/-- Campbell, INTEGERS 24 (2024), A94, Conjecture 1, p. 8. -/
def conjecture_one : Prop :=
  ∀ r s n : ℕ, 1 ≤ r → ¬ (r=1 ∧ s=0) →
    2^(r*s) ≤ n → n < 2^(r*(s+1)) → cost 2 n ≤ (r+1)*s + 2^r - 2

theorem against (r s : ℕ) (hr : 800≤r) (hs : 2^r ≤ s) :
    ∃ n : ℕ, 2^(r*s) ≤ n ∧ n < 2^(r*(s+1)) ∧ (r+1)*s+2^r-2 < cost 2 n := by
  obtain ⟨n,hl,hu,hc⟩ := defeats safe_two hr hs (lt_of_lt_of_le (by positivity) hs)
  have : 0 < 2^r := by positivity
  exact ⟨n,hl,hu,by omega⟩

theorem refutation : ¬ conjecture_one := by
  intro h
  obtain ⟨r,hr⟩ : ∃ r : ℕ, 800≤r := ⟨800,le_rfl⟩
  obtain ⟨n,hl,hu,he⟩ := against r (2^r) hr le_rfl
  exact he.not_ge (h r (2^r) n (by omega) (by omega) hl hu)

def predicted (r s : ℕ) : Finset ℕ :=
  (Finset.Ico (2^(r*s)) (2^(r*(s+1)))).filter
    (fun n => cost 2 n ≤ (r+1)*s+2^r-2)

theorem few_predicted (r s : ℕ) (hr : 800≤r) (hs : 2^r ≤ s) :
    (predicted r s).card ≤ 2^(3*r*s/4) := by
  have hp := lt_of_lt_of_le (by positivity : 0<2^r) hs
  have hu : 50≤r*s := by nlinarith
  have he : s+2^r ≤ r*s/(100*4) := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith
  rw [mul_assoc]
  apply code_count safe_two.two
  intro n hn
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hn
  have hl := (Finset.mem_Ico.mp hi).1
  have hp : 0<n := lt_of_lt_of_le (by positivity) hl
  obtain ⟨t,u,ht,hm,hv,hw⟩ := description (optimal (by decide : 1≤2) hp) safe_two hl
  have hh := code_length safe_two.two t
  rw [Nat.succ_mul] at hc
  exact ⟨t,ht,by omega⟩

theorem binary_exception (N : ℕ) (hN : 2^50 ≤ N) :
    (exceptions 2 4 N).card ^ 4 ≤ N^3 := power_saving safe_two hN

theorem binary_density :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
      (fun n => ratio 2 n ≤ (801:ℝ)/800)).card : ℝ) / N) atTop (𝓝 0) := by
  have h : (801:ℝ)/800 = factor 4 := by norm_num [factor]
  rw [h]
  exact density_zero safe_two

theorem binary_no_limit : ¬ Tendsto (ratio 2) atTop (𝓝 1) := no_asymptotic safe_two

end Campbell
