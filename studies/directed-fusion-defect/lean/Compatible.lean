import Envelope
import Overlay

noncomputable section
namespace Fusion
variable {ι : Type*}

def edge (G : Graph ι) (i j : ι) := i ≠ j ∧ 0 < G.w i j + G.w j i

theorem flip_edge {G : Graph ι} {i j : ι} (h : edge G i j) : edge G j i :=
  ⟨h.1.symm,by rw [add_comm]; exact h.2⟩

theorem no_edge {G : Graph ι} {i j : ι} (hne : i ≠ j) (h : ¬edge G i j) :
    G.w i j = 0 ∧ G.w j i = 0 := by
  have a : G.w i j + G.w j i ≤ 0 := le_of_not_gt fun e => h ⟨hne,e⟩
  constructor <;> linarith only [a,G.pos i j,G.pos j i]

theorem retain {G : Graph ι} {q : Flow ι} {x z : ι → ℝ} (h : G.tight q x)
    (hk : ∀ i j, edge G i j → z j < z i → x j < x i) : G.tight q z := by
  refine ⟨h.1,fun i j hij => ?_⟩
  by_cases he : edge G i j
  · exact h.2 i j (hk i j he hij)
  obtain ⟨a,b⟩ := no_edge (fun e => hij.ne (congrArg z e.symm)) he
  rw [a]
  exact ⟨le_antisymm ((h.1.2 i j).trans_eq a) (h.1.1 i j),
    le_antisymm ((h.1.2 j i).trans_eq b) (h.1.1 j i)⟩

theorem crossed {G : Graph ι} {q : Flow ι} {x z : ι → ℝ} {i j : ι} (he : edge G i j)
    (h : G.tight q x) (hx : x i < x j) (hz : z j < z i) : ¬ G.tight q z := by
  intro k
  obtain ⟨a,b⟩ := h.2 j i hx
  obtain ⟨c,d⟩ := k.2 i j hz
  linarith only [a,b,c,d,he.2]

variable [Fintype ι] (M : Mass ι) (G H : Graph ι)

def safe := ∀ i j, edge G i j → 0 ≤ margin M H i j

def stable := ∀ x q, G.tight q x → G.tight q (prox M H x)

theorem reversal (i j : ι) (hne : i ≠ j) (hd : margin M H i j < 0) :
    ∃ x, x i < x j ∧ prox M H x j < prox M H x i := by
  obtain ⟨x,a,b,c⟩ := realize M H i j hne (show 0 < -margin M H i j/2 by linarith)
  exact ⟨x,by linarith,by linarith⟩

theorem stable_iff : stable M G H ↔ safe M G H := by
  constructor
  · intro h i j e
    by_contra! hn
    obtain ⟨x,ha,hb⟩ := reversal M H i j e.1 hn
    exact crossed e (G.greedy_tight x) ha hb (h x _ (G.greedy_tight x))
  intro h x q hq
  exact retain hq fun i j e => ((respects_iff M H i j e.1).mpr (h i j e)) x

def exactPair := ∀ y, prox M (G+H) y = prox M H (prox M G y)

theorem pair_iff : exactPair M G H ↔ safe M G H := by
  rw [← stable_iff]
  constructor
  · intro h x q hq
    obtain ⟨r,hr⟩ := optimal_flow M H x
    have e := h (shift M x q)
    rw [inverse M G x q hq] at e
    conv_lhs at e => arg 3; arg 2; rw [hr.2]
    exact ((joint_iff G H q r _ M hq.1 hr.1.1).mp e).1
  intro h y
  obtain ⟨q,hq⟩ := optimal_flow M G y
  obtain ⟨r,hr⟩ := optimal_flow M H (prox M G y)
  have a := h _ q hq.1
  have b := (joint_iff G H q r _ M hq.1.1 hr.1.1).mpr ⟨a,inverse M H _ _ hr.1⟩
  rwa [← hr.2,← hq.2] at b

end Fusion
