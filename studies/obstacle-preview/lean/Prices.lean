import Policies

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

namespace Net
variable (G : Net ι)
variable [DecidableEq ι]

theorem policy_sub (A : Finset ι) (U W f g : ι → ℝ) :
    G.policy A U f - G.policy A W g = G.policy A (U-W) (f-g) := by
  apply G.policy_test
  intro i
  simp only [rule,Pi.sub_apply,G.mix_sub]
  rw [G.bellman A U f i, G.bellman A W g i]
  split <;> ring

theorem policy_scale (A : Finset ι) (f : ι → ℝ) (t : ℝ) :
    t • G.policy A 0 f = G.policy A 0 (t • f) := by
  apply G.policy_test
  intro i
  simp only [rule, G.mix_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  rw [G.bellman A 0 f i,Pi.zero_apply]
  split <;> ring

def unit (j i : ι) : ℝ := if i = j then 1 else 0

def green (A : Finset ι) (t j : ι) := G.policy A 0 (unit j) t

def price (D : Data ι) (A : Finset ι) (t j : ι) :=
  (D.a j - min (D.a j) (D.d j)) * G.green A t j

theorem green_pos (A : Finset ι) (t j : ι) : 0 ≤ G.green A t j :=
  G.policy_pos A le_rfl (show 0 ≤ unit j by intro i; simp [unit]; split <;> norm_num) t

theorem price_pos (D : Data ι) (A : Finset ι) (t j : ι) : 0 ≤ G.price D A t j :=
  mul_nonneg (sub_nonneg.mpr (min_le_left ..)) (G.green_pos A t j)

omit [Fintype ι] in
theorem saving (D : Data ι) {S : Finset ι} {j : ι} (hj : j ∉ S) :
    D.rad S - D.rad (insert j S) =
      (D.a j - min (D.a j) (D.d j)) • unit j := by
  ext i
  by_cases h : i = j
  · simp [Data.rad,h,hj,unit]
  · simp [Data.rad,h,unit]

theorem policy_price (D : Data ι) (A S : Finset ι) (t : ι) :
    G.policy A D.W (D.rad S) t =
      G.policy A D.W D.a t - ∑ j ∈ S, G.price D A t j := by
  induction S using Finset.induction_on with
  | empty =>
    have he : D.rad ∅ = D.a := by ext; simp [Data.rad]
    simp [he]
  | @insert j S hj ih =>
    have he := G.policy_sub A D.W D.W (D.rad S) (D.rad (insert j S))
    rw [sub_self,saving D hj,← G.policy_scale] at he
    have hd := congrFun he t
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hd
    rw [Finset.sum_insert hj]
    change _ = _ - ((D.a j - min (D.a j) (D.d j)) * G.policy A 0 (unit j) t + _)
    linarith only [hd,ih]

theorem synthesis (D : Data ι) (k : ℕ) (t : ι) (z : ℝ) :
    G.possible D k (target t z) ↔
      ∃ A S : Finset ι, S.card ≤ k ∧
        G.policy A D.W D.a t - ∑ j ∈ S, G.price D A t j ≤ z := by
  rw [G.minimax]
  constructor
  · rintro ⟨S,hS,hs⟩
    obtain ⟨A,he⟩ := G.greedy_stop D.half (D.rad_nonneg S)
    refine ⟨A,S,hS,?_⟩
    rw [← G.policy_price,← he]
    exact hs
  · rintro ⟨A,S,hS,hs⟩
    rw [← G.policy_price] at hs
    exact ⟨S,hS,(G.dominated A D.half (D.rad_nonneg S) t).trans hs⟩

end Net
end Preview
