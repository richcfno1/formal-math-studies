import Nonattainment

/-! # Principal statements in terms of the Birkhoff coefficient -/
namespace Projective
variable {H I J K : Type}
  [Fintype H] [Nonempty H] [Fintype I] [Nonempty I]
  [Fintype J] [Nonempty J] [Fintype K] [Nonempty K]

theorem exact_at_cap {A : Matrix H I ℝ} {a : ℝ} (h : Cap A a) :
    tau A = a ↔ Exact A a :=
  ⟨fun e => e ▸ tau_exact h.1,fun e => exact_unique (tau_exact h.1) e⟩

theorem triple_criterion {A : Matrix H I ℝ} {B : Matrix I J ℝ} {C : Matrix J K ℝ}
    (hA : Positive A) (hB : Positive B) (hC : Positive C)
    (ha : 0 < tau A) (hb : 0 < tau B) (hc : 0 < tau C) :
    tau (A*(B*C)) = tau A * (tau B * tau C) ↔
      tau (A*B) = tau A*tau B ∧ B.rank ≤ 2 ∧ tau (B*C) = tau B*tau C := by
  have h := (tau_exact hA).1
  have g := (tau_exact hB).1
  have f := (tau_exact hC).1
  rw [exact_at_cap (cap_mul h (cap_mul g f)),exact_at_cap (cap_mul h g),exact_at_cap (cap_mul g f)]
  exact local_triple ⟨ha,h.2.2.1⟩ ⟨hb,g.2.2.1⟩ ⟨hc,f.2.2.1⟩ h g f

theorem chain_criterion (A : Layer H I) (C : Cascade K I) :
    tau (A.data * composite C) = A.rate * budget C ↔ localTests A C := by
  rw [exact_at_cap (cap_mul A.bound (cascade_cap C).2),local_to_global]

theorem quantitative_product {A : Matrix H I ℝ} {B : Matrix I J ℝ}
    (hA : Positive A) (hB : Positive B) (ha : 0 < tau A) (hb : 0 < tau B) :
    let a := tau A
    let b := tau B
    let t := tau (A*B)
    let E := sInf (scores A B a b)
    (a*b-t)*((1-a)*(1-b))^2 ≤ a*b*E ∧
    factor a b*E ≤ 4*(a*b-t)*((1+a)*(1+b))^2 := by
  have h := (tau_exact hA).1
  have g := (tau_exact hB).1
  exact stability ⟨ha,h.2.2.1⟩ ⟨hb,g.2.2.1⟩ h g (tau_exact (pos_mul hA hB))

theorem power_criterion [DecidableEq I] {D : Matrix I I ℝ} (hd : Positive D)
    (ht : 0 < tau D) (n : ℕ) :
    (tau (D^(n+3)) = tau D^(n+3) ↔ tau (D^2) = tau D^2 ∧ D.rank ≤ 2) ∧
    (tau (D^(n+3)) = tau D^(n+3) ↔ Balanced D (tau D)) ∧
    (tau (D^(n+3)) = tau D^(n+3) ↔ ∀ m : ℕ, tau (D^(m+1)) = tau D^(m+1)) := by
  have h := (tau_exact hd).1
  have ha : Interior (tau D) := ⟨ht,h.2.2.1⟩
  exact ⟨square_rank_test ha h n,test_iff ha h n,all_or_strict hd ht n⟩

theorem diagonal_optimization (C : Cascade K I) :
    IsLUB {a | ∃ M, full C M ∧ tau M = a} (pathValue C) ∧
    (∀ M, gated C M → tau M ≤ pathValue C) ∧
    ∃ M, thin C M ∧ tau M = pathValue C :=
  ⟨positive_supremum C,path_optimum C⟩

end Projective
