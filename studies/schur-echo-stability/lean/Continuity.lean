import Bound

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

def ContinuousPath (f : ℝ → ℕ → ℝ) := ∀ i, ContinuousAt (fun t => f t i) 0

theorem sum_ct (h : ContinuousPath f) (n : ℕ) :
    ContinuousAt (fun t => ∑ i ∈ range n, f t i) 0 := by
  induction n with
  | zero => simp [continuousAt_const]
  | succ n ih =>
    simp only [sum_range_succ]
    exact ih.add (h n)

theorem row_ct (hm : ContinuousPath f) (hp : ContinuousPath g) (n k : ℕ) :
    ContinuousAt (fun t => row (f t) (g t) n k) 0 :=
  sum_ct (f := fun t i => g t i * f t (lag i k)) (fun i => (hp i).mul (hm _)) _

theorem form_ct (w p : ℕ → ℝ) (hg : ContinuousPath g) (n k : ℕ) :
    ContinuousAt (fun t => form w p (g t) n k) 0 :=
  sum_ct (f := fun t i => p i * row w (g t) k i)
    (fun i => continuousAt_const.mul
      (row_ct (f := fun _ => w) (fun _ => continuousAt_const) hg k i)) _

theorem up_ct (h : ContinuousPath f) : ContinuousPath (fun t => up (f t)) := by
  intro i
  cases i with
  | zero => exact continuousAt_const
  | succ i => exact h i

theorem poly_ct (h : ContinuousPath f) (n : ℕ) :
    ContinuousPath (fun t => P (f t) n) ∧ ContinuousPath (fun t => Q (f t) n) ∧
    ContinuousAt (fun t => D (f t) n) 0 := by
  induction n with
  | zero =>
    simp only [P,Q,pair,D]
    exact ⟨fun _ => continuousAt_const,fun _ => continuousAt_const,continuousAt_const⟩
  | succ n ih =>
    obtain ⟨hp,hq,hd⟩ := ih
    have hu := up_ct hp
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · simp only [stepP]
      exact (hu i).add ((h n).mul (hq i))
    · simp only [stepQ]
      exact (hq i).add ((h n).mul (hu i))
    · simp only [D]
      exact hd.mul (continuousAt_const.sub ((h n).pow 2))

theorem path_regular (hf : ContinuousPath f) (hn : ∀ t, f t 0 = 1) (hp : Positive (f 0) n) :
    ContinuousPath (fun t => solve (f t) n) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), Fit (f t) (solve (f t) n) n := by
  induction n with
  | zero =>
    simp only [solve]
    exact ⟨fun _ => continuousAt_const,Eventually.of_forall fun t => ⟨hn t, by simp⟩⟩
  | succ n ih =>
    obtain ⟨ha,he⟩ := ih (pd_short hp)
    obtain ⟨hs,_,hd⟩ := poly_ct ha n
    have h0 := dpos (decode_positive (hn 0) (pd_short hp)).2
    constructor
    · intro i
      by_cases hi : i = n
      · simp only [solve,hi,ite_true,next]
        exact (row_ct hf (up_ct hs) _ _).neg.div hd h0.ne'
      · simp only [solve,ite_eq_right hi]
        exact ha i
    · have he' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D (solve (f t) n) n :=
        continuousAt_const.eventually_lt hd h0
      exact (he.and he').mono (fun _ h => extend_fit h.1 h.2)

end Echo
