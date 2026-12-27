import Front

noncomputable section

open Finset
namespace Rescue
variable {V : Type} [Fintype V] [LinearOrder V]

def lead (a b : V) : Equiv.Perm V :=
  if h : a ≠ b then (front_exists h).choose else 1

def kick (a b : V) : Search V :=
  atom (lead a b * Equiv.swap a b) - atom (lead a b)

theorem lead_ok {a b : V} (h : a ≠ b) : Front (lead a b) a b := by
  simpa [lead, h] using (front_exists h).choose_spec

theorem kick_self (a : V) : kick a a = 0 := by
  unfold kick
  rw [Equiv.swap_self, show Equiv.refl V = (1 : Equiv.Perm V) from rfl, mul_one, sub_self]

theorem kick_pair (a b i j : V) :
    kick a b (earlier i j) =
    (if i = a then if j = b then 1 else 0 else 0) -
    (if j = a then if i = b then 1 else 0 else 0) := by
  by_cases h : a = b
  · subst b; simp [kick_self]; split_ifs <;> norm_num
  change earlier i j (lead a b * _) - earlier i j (lead a b) = _
  rw [front_compare (lead_ok h)]
  split_ifs <;> rfl

theorem kick_triple (a b i j k : V) : kick a b (last i j k) = 0 := by
  by_cases h : a = b
  · simp [h, kick_self]
  exact sub_eq_zero.mpr (front_last (lead_ok h) i j k)

def transport (D : V → V → ℝ) : Search V := ∑ a, ∑ b, D a b • kick a b

theorem flow_pair (D : V → V → ℝ) (i j : V) :
    transport D (earlier i j) = D i j - D j i := by
  simp [transport, LinearMap.sum_apply, kick_pair, mul_sub, sum_sub_distrib]

theorem flow_triple (D : V → V → ℝ) (i j k : V) : transport D (last i j k) = 0 := by
  simp [transport, LinearMap.sum_apply, kick_triple]

theorem flow_const (D : V → V → ℝ) : transport D (fun _ => 1) = 0 := by
  simp [transport, LinearMap.sum_apply, kick, atom]

def budget (D : V → V → ℝ) : ℝ := ∑ a, ∑ b, |D a b|

theorem flow_bound (D : V → V → ℝ) (f : Equiv.Perm V → ℝ) (hf : ∀ r, 0 ≤ f r) :
    |transport D f| ≤ budget D * ∑ r, f r := by
  simp only [transport, budget, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have l (r : Equiv.Perm V) := single_le_sum (f := f) (fun r _ => hf r) (mem_univ r)
  change |f (lead a b * Equiv.swap a b) - f (lead a b)| ≤ _
  rw [abs_le]
  constructor <;> linarith [l (lead a b), l (lead a b * Equiv.swap a b),
    hf (lead a b), hf (lead a b * Equiv.swap a b)]

def perturb (D : V → V → ℝ) (t : ℝ) : Search V :=
  uniform V + (t / 2) • transport D

theorem perturb_prob (D : V → V → ℝ) {t : ℝ} (h : |t| * budget D ≤ 2 * (total V)⁻¹) :
    Prob (perturb D t) := by
  constructor
  · simp [perturb, uniform_prob.mass, flow_const]
  intro f hf
  have a : 0 ≤ ∑ r, f r := sum_nonneg fun r _ => hf r
  have b := mul_le_mul_of_nonneg_right h a
  have c := mul_le_mul_of_nonneg_left (flow_bound D f hf) (abs_nonneg t)
  rw [← abs_mul] at c
  rw [perturb, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, uniform_apply]
  linarith [(abs_le.mp c).1]

def Circulation (D : V → V → ℝ) : Prop :=
  (∀ i j, D i j = -D j i) ∧ ∀ i, ∑ j, D i j = 0

theorem realization {D : V → V → ℝ} (hd : Circulation D) (t : ℝ) (i j : V) :
    perturb D t (earlier i j) = off i j / 2 + t * D i j := by
  rw [perturb, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    uniform_order, flow_pair, hd.1 j i]
  ring

theorem perturb_balanced {D : V → V → ℝ} (hd : Circulation D) (t : ℝ) :
    Balanced (perturb D t) := by
  constructor
  · intro i
    simp only [rank, realization hd, sum_add_distrib, ← mul_sum, hd.2,
      div_eq_mul_inv, ← sum_mul, off_sum, mul_zero, add_zero]
  intro i j k h
  simp [perturb, flow_triple, uniform_balanced.2 i j k h]

end Rescue
