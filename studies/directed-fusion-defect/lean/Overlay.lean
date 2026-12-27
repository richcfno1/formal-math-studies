import Prox

noncomputable section
namespace Fusion
variable {ι : Type*}

variable (G H : Graph ι) (q r : Flow ι) (x : ι → ℝ)

theorem overlay (a : G.box q) (b : H.box r) : (G+H).box (q+r) :=
  ⟨fun i j => add_nonneg (a.1 i j) (b.1 i j),fun i j => add_le_add (a.2 i j) (b.2 i j)⟩

variable [Fintype ι]

theorem total_flow : divg (q+r) = divg q + divg r := by
  funext i
  simp only [divg,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem total_energy : (G+H).energy x = G.energy x + H.energy x := by
  change (∑ i, ∑ j, (G.w i j + H.w i j) * _) = _
  simp only [Graph.energy,add_mul,Finset.sum_add_distrib]

theorem total_slack :
    (G+H).slack x (q+r) = G.slack x q + H.slack x r := by
  simp only [Graph.slack,total_energy,total_flow,pair,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem no_cancel (a : G.box q) (b : H.box r) :
    (G+H).tight (q+r) x ↔ G.tight q x ∧ H.tight r x := by
  rw [← Graph.slack_zero _ _ _ (overlay G H q r a b),total_slack,
    ← G.slack_zero x q a,← H.slack_zero x r b]
  have ha := G.slack_pos x q a
  have hb := H.slack_pos x r b
  constructor
  · intro h
    constructor <;> linarith
  rintro ⟨h₁,h₂⟩
  rw [h₁,h₂,add_zero]

variable (M : Mass ι)

theorem chain_shift : shift M (shift M x r) q = shift M x (q+r) := by
  funext i
  simp only [shift,total_flow,Pi.add_apply]
  ring

theorem joint_iff (a : G.box q) (b : H.box r) :
    prox M (G+H) (shift M (shift M x r) q) = x ↔
      G.tight q x ∧ prox M H (shift M x r) = x := by
  rw [chain_shift,converse M (G+H) x _ (overlay G H q r a b),no_cancel G H q r x a b,
    converse M H x r b]

end Fusion
