import Obstruction

noncomputable section
namespace Fusion
variable {ι : Type*}

structure Window (ι : Type*) where
  graph : Band ι
  noise : Noise ι

structure Action (ι : Type*) where
  graph : Graph ι
  bias : ι → ℝ

namespace Action
instance : Zero (Action ι) := ⟨⟨0,0⟩⟩
instance : Add (Action ι) := ⟨fun a b => ⟨a.graph+b.graph,a.bias+b.bias⟩⟩

theorem ext {a b : Action ι} (h : a.graph = b.graph) (e : a.bias = b.bias) : a = b := by
  cases a
  cases b
  congr
end Action

namespace Window
instance : Zero (Window ι) :=
  ⟨⟨⟨0,0,le_rfl⟩,⟨0,fun _ => le_rfl⟩⟩⟩
instance : Add (Window ι) :=
  ⟨fun A B => ⟨⟨A.graph.lo+B.graph.lo,A.graph.hi+B.graph.hi,
    fun i j => add_le_add (A.graph.ordered i j) (B.graph.ordered i j)⟩,
    ⟨A.noise.e+B.noise.e,fun i => add_nonneg (A.noise.pos i) (B.noise.pos i)⟩⟩⟩

def admits (A : Window ι) (a : Action ι) :=
  A.graph.admits a.graph ∧ ∀ i, |a.bias i| ≤ A.noise.e i

theorem inhabited (A : Window ι) : A.admits ⟨A.graph.hi,0⟩ :=
  ⟨⟨A.graph.ordered,le_rfl⟩,fun i => by simpa using A.noise.pos i⟩

theorem at_zero {a : Action ι} : (0 : Window ι).admits a ↔ a = 0 := by
  refine ⟨fun h => Action.ext (graph_ext fun i j =>
    le_antisymm (h.1.2 i j) (h.1.1 i j)) (funext fun i => abs_nonpos_iff.mp (h.2 i)),?_⟩
  rintro rfl
  exact inhabited 0

theorem combine {A B : Window ι} {a b : Action ι} (ha : A.admits a) (hb : B.admits b) :
    (A+B).admits (a+b) := by
  refine ⟨⟨fun i j => add_le_add (ha.1.1 i j) (hb.1.1 i j),
    fun i j => add_le_add (ha.1.2 i j) (hb.1.2 i j)⟩,fun i => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (ha.2 i) (hb.2 i))

theorem cut {a b c d x : ℝ} (h : a ≤ b) (k : c ≤ d) (hl : a+c ≤ x) (hu : x ≤ b+d) :
    ∃ u v, (a ≤ u ∧ u ≤ b) ∧ (c ≤ v ∧ v ≤ d) ∧ x = u+v := by
  let z := max a (x-d)
  have hz : z ≤ min b (x-c) :=
    max_le (le_min h (by linarith)) (le_min (by linarith) (by linarith))
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hz
  exact ⟨z,x-z,⟨le_max_left _ _,h₁⟩,
    ⟨by linarith,by linarith only [show x-d ≤ z from le_max_right ..]⟩,by ring⟩

theorem separate {A B : Window ι} {a : Action ι} (h : (A+B).admits a) :
    ∃ b c, A.admits b ∧ B.admits c ∧ a = b+c := by
  have g (i j : ι) := cut (A.graph.ordered i j) (B.graph.ordered i j)
    (x := a.graph.w i j) (h.1.1 i j) (h.1.2 i j)
  choose f k hf using g
  have e (i : ι) := cut (neg_le_self (A.noise.pos i)) (neg_le_self (B.noise.pos i))
    (x := a.bias i) (by rw [← neg_add]; exact (abs_le.mp (h.2 i)).1) (abs_le.mp (h.2 i)).2
  choose u v hu using e
  refine ⟨⟨⟨f,fun i j => (A.graph.lo.pos i j).trans (hf i j).1.1⟩,u⟩,
    ⟨⟨k,fun i j => (B.graph.lo.pos i j).trans (hf i j).2.1.1⟩,v⟩,?_,?_,?_⟩
  · exact ⟨⟨fun i j => (hf i j).1.1,fun i j => (hf i j).1.2⟩,
      fun i => abs_le.mpr (hu i).1⟩
  · exact ⟨⟨fun i j => (hf i j).2.1.1,fun i j => (hf i j).2.1.2⟩,
      fun i => abs_le.mpr (hu i).2.1⟩
  exact Action.ext (graph_ext fun i j => (hf i j).2.2) (funext fun i => (hu i).2.2)
end Window

end Fusion
