import Five
import RoutePrice

/-!
The five-cell bound for separation has no constant analogue for upper
budgets. A line of n+1 coupled pairs has critical relaxation 1/(n+3).
-/

noncomputable section
namespace Graft
open scoped Classical

variable (n : ℕ)

abbrev Node := Fin (n+2)

def fixedSites (u : Node n) : Profile ℝ Unit :=
  ⟨fun _ => if u.val = n+1 then 1 else 0,
   fun _ => if u.val = 0 ∨ u.val = n+1 then 0 else 1⟩

def linked (skip : ℕ) (u v : Node n) : Prop :=
  (u.val+1 = v.val ∧ u.val ≠ skip) ∨ (v.val+1 = u.val ∧ v.val ≠ skip)

def lineBudget (skip : ℕ) : Budget (Node n) where
  base u v := if linked n skip u v then 0 else 1
  rate _ _ := 1
  base_symm u v := by
    have h : linked n skip u v ↔ linked n skip v u := or_comm
    split_ifs <;> first | rfl | tauto
  rate_symm _ _ := rfl
  base_ok _ _ := by split <;> norm_num
  rate_ok _ _ := zero_le_one

def fee (_ : Node n) (_ : Unit) : ℝ := 1

def critical := 1 / ((n:ℝ)+3)

def whole := lineBudget n (n+1)

theorem full_path (v : Node n) : Route (whole n) 0 v 0 (v.val:ℝ) := by
  obtain ⟨i,hi⟩ := v
  induction i with
  | zero =>
    change Route (whole n) 0 0 0 (↑(0:ℕ))
    rw [Nat.cast_zero]
    exact .stay _
  | succ i ih =>
    let u : Node n := ⟨i, by omega⟩
    let v : Node n := ⟨i+1, hi⟩
    have h : linked n (n+1) u v := Or.inl ⟨rfl, by dsimp [u]; omega⟩
    have hb : (whole n).base u v = 0 := by simp [whole,lineBudget,h]
    have hh := Route.join (ih (show i < n+2 by omega)) (Route.direct (B:=whole n) u v)
    change Route (whole n) 0 v (0+(whole n).base u v) ((i:ℝ)+1) at hh
    rw [hb, add_zero] at hh
    change Route (whole n) 0 v 0 (↑(i+1))
    rw [Nat.cast_succ]
    exact hh

theorem chain_bound {r : ℝ}
    (h : affordable line (fixedSites n) (whole n) (fee n) r) : critical n ≤ r := by
  obtain ⟨_,P,hp⟩ := h
  have hh := path_necessary line _ _ _ hp _ _ _ _ (full_path n (Fin.last (n+1))) () ()
  norm_num [fixedSites, soften, line, Fin.last, fee] at hh
  unfold critical
  rw [div_le_iff₀ (by positivity)]
  linarith

def ramp (u : Node n) := ((u.val:ℝ)+1)*critical n

theorem ramp_range (u : Node n) : 0 ≤ ramp n u ∧ ramp n u ≤ 1 := by
  have he : (u.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show u.val ≤ n+1 by omega)
  unfold ramp critical
  rw [← mul_div_assoc, mul_one]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem chain_solution : affordable line (fixedSites n) (whole n) (fee n) (critical n) := by
  have hc : 0 ≤ critical n := by unfold critical; positivity
  have hp : ((n:ℝ)+3)*critical n = 1 := mul_div_cancel₀ 1 (by positivity)
  refine ⟨hc, fun u => ⟨ramp n u,0⟩, fun u => ⟨le_rfl, ?_⟩, ?_⟩
  · intro i
    simp only [reach, soften, fixedSites, fee, line, mul_one, add_zero]
    by_cases hu : u.val = n+1
    · simp only [hu, ↓reduceIte, or_true, ramp, Nat.cast_succ, zero_add]
      rw [abs_le]
      constructor <;> linarith
    · by_cases hz : u.val = 0
      · simp [hz,ramp,abs_of_nonneg hc]
      · simp only [hu,hz, ↓reduceIte, false_or, sub_zero, abs_of_nonneg (ramp_range n u).1]
        linarith [(ramp_range n u).2]
  · intro u v
    simp only [gap, line, allowance, whole, lineBudget, add_zero, mul_one]
    split
    next h =>
      rw [zero_add, abs_le]
      rcases h with h | h
      · rw [ramp, ramp, ← h.1, Nat.cast_succ]
        constructor <;> linarith
      · rw [ramp, ramp, ← h.1, Nat.cast_succ]
        constructor <;> linarith
    next =>
      rw [abs_le]
      constructor <;> linarith [(ramp_range n u).1, (ramp_range n u).2,
        (ramp_range n v).1, (ramp_range n v).2]

theorem chain_price :
    roadPrice line (fixedSites n) (whole n) (fee n) = 1/((n:ℝ)+3) := by
  have h := price_condition line (fixedSites n) (whole n) (fee n)
    (fun _ _ => zero_lt_one)
  exact le_antisymm ((h _).mp (chain_solution n)) (chain_bound n ((h _).mpr le_rfl))

theorem chain_fails :
    ¬ affordable line (fixedSites n) (whole n) (fee n) 0 := by
  intro h
  exact (show 0 < critical n by unfold critical; positivity).not_ge (chain_bound n h)

def splitAt (k : ℕ) (u : Node n) : Bud ℝ := ⟨if u.val ≤ k then 0 else 1,0⟩

theorem any_cut (k : ℕ) (hk : k ≤ n) :
    affordable line (fixedSites n) (lineBudget n k) (fee n) 0 := by
  refine ⟨le_rfl, splitAt n k, fun u => ⟨le_rfl, ?_⟩, ?_⟩
  · intro i
    simp only [reach, line, fixedSites, soften, splitAt, zero_mul, add_zero]
    split_ifs <;> norm_num <;> omega
  · intro u v
    simp only [gap, line, splitAt, allowance, lineBudget, zero_mul, add_zero]
    unfold linked
    split_ifs <;> norm_num <;> omega

end Graft
