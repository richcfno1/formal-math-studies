import Fidelity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Fusion
variable {ι : Type*}

variable [Fintype ι] (M : Mass ι) (G : Graph ι) (y x : ι → ℝ)

theorem exists_fit : ∃ z q, KKT M G y z q := by
  have h : Continuous (fun q => dual M y q) := by
    unfold dual divg
    simp only [div_eq_mul_inv]
    fun_prop
  have hn : (Set.Icc (0 : Flow ι) G.w).Nonempty := ⟨0,le_rfl,G.pos⟩
  obtain ⟨q,hq,hm⟩ := isCompact_Icc.exists_isMaxOn hn h.continuousOn
  refine ⟨back M y q,q,dual_tight G M y q hq (fun v hv => hm hv),?_⟩
  funext i
  exact (sub_add_cancel _ _).symm

def prox := (exists_fit M G y).choose

theorem optimal_flow : ∃ q, KKT M G y (prox M G y) q :=
  (exists_fit M G y).choose_spec

theorem optimal : solves M G y (prox M G y) := by
  obtain ⟨q,h⟩ := optimal_flow M G y
  exact h.solves

theorem minimizing : solves M G y x ↔ prox M G y = x := by
  obtain ⟨q,h⟩ := optimal_flow M G y
  exact ⟨h.only x,fun e => e ▸ optimal M G y⟩

theorem inverse (q : Flow ι) (h : G.tight q x) : prox M G (shift M x q) = x :=
  (minimizing ..).mp (KKT.solves (q := q) ⟨h,rfl⟩)

theorem onto : Function.Surjective (prox M G) :=
  fun x => ⟨_,inverse M G x _ (G.greedy_tight x)⟩

theorem base : prox M 0 y = y := by
  have h := inverse M 0 y 0 ⟨⟨le_rfl,le_rfl⟩,fun _ _ _ => ⟨rfl,rfl⟩⟩
  rwa [show shift M y 0 = y by funext i; simp [shift,divg]] at h

theorem shift_eq {q r : Flow ι} (h : shift M x q = shift M x r) : divg q = divg r := by
  funext i
  have ha := congrFun h i
  simp only [shift,add_right_inj] at ha
  exact (div_left_inj₀ (M.pos i).ne').mp ha

theorem converse (q : Flow ι) (h : G.box q) :
    prox M G (shift M x q) = x ↔ G.tight q x := by
  refine ⟨fun e => ?_,inverse M G x q⟩
  obtain ⟨r,hr⟩ := optimal_flow M G (shift M x q)
  rw [e] at hr
  rw [← G.slack_zero x q h, Graph.slack,shift_eq M x hr.2]
  exact (G.slack_zero x r hr.1.1).mpr hr.1

end Fusion
