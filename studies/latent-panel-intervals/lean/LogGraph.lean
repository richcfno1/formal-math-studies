import Scale
import Closure

/-! Turning covariance bands into a graph independent of prevalence. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

def graph (B : Box ι) : Arcs (Vertex ι)
  | (true,i), (false,j) => (B.lo i j).image fun c => -Real.log c
  | (false,i), (true,j) => (B.hi i j).image Real.log
  | _,_ => ∅

def ceiling (B : Box ι) (p : ℝ) (i : ι) := Real.log (cap B p i)

def score (x : ι → ℝ) (i : ι) := Real.log (x i)

variable {B : Box ι} {p : ℝ} {x : ι → ℝ}

theorem graph_paired (h : Regular B) : Paired (graph B) := by
  rintro ⟨b,i⟩ ⟨c,j⟩
  cases b <;> cases c <;> simp only [mirror,graph,Bool.not_true,Bool.not_false]
  · rw [h.hiSym i j]
  · rw [h.loSym i j]

theorem graph_iff (h : Regular B) (h0 : ∀ i, 0 < x i) :
    Between B (products x) ↔ Potential (graph B) (signed (score x)) := by
  constructor
  · rintro ⟨hl,hu⟩ ⟨b,i⟩ ⟨c,j⟩ a ha
    cases b <;> cases c <;> simp only [graph,notMem_empty,mem_image] at ha
    · obtain ⟨v,hv,rfl⟩ := ha
      have he := (Real.log_le_log_iff (mul_pos (h0 i) (h0 j)) (h.hiPos i j v hv)).mpr (hu i j v hv)
      rw [Real.log_mul (h0 i).ne' (h0 j).ne'] at he
      change Real.log (x j) ≤ -Real.log (x i) + Real.log v
      linarith
    · obtain ⟨v,hv,rfl⟩ := ha
      have he := (Real.log_le_log_iff (h.loPos i j v hv) (mul_pos (h0 i) (h0 j))).mpr (hl i j v hv)
      rw [Real.log_mul (h0 i).ne' (h0 j).ne'] at he
      change -Real.log (x j) ≤ Real.log (x i) + -Real.log v
      linarith
  · intro he
    constructor
    · intro i j v hv
      have ha : -Real.log (x j) ≤ Real.log (x i) + -Real.log v :=
        he (plus i) (minus j) _ (mem_image.mpr ⟨v,hv,rfl⟩)
      apply (Real.log_le_log_iff (h.loPos i j v hv) (mul_pos (h0 i) (h0 j))).mp
      rw [Real.log_mul (h0 i).ne' (h0 j).ne']
      linarith
    · intro i j v hv
      have ha : Real.log (x j) ≤ -Real.log (x i) + Real.log v :=
        he (minus i) (plus j) _ (mem_image.mpr ⟨v,hv,rfl⟩)
      apply (Real.log_le_log_iff (mul_pos (h0 i) (h0 j)) (h.hiPos i j v hv)).mp
      rw [Real.log_mul (h0 i).ne' (h0 j).ne']
      linarith

variable [DecidableEq ι] [Fintype ι]

theorem log_lift (h : Regular B) (hp : Inside p) :
    (∃ q, Matches B p q ∧ score (loading p q) = x) ↔
    Potential (graph B) (signed x) ∧ ∀ i, x i ≤ ceiling B p i := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨h0,hc,hb⟩ := (loading_iff h hp).mp ⟨q,hq,rfl⟩
    exact ⟨(graph_iff h h0).mp hb, fun i =>
      (Real.log_le_log_iff (h0 i) (cap_pos h hp i)).mpr (hc i)⟩
  · rintro ⟨hg,hc⟩
    let y (i : ι) := Real.exp (x i)
    have he : score y = x := funext fun i => Real.log_exp _
    have h0 (i : ι) : 0 < y i := Real.exp_pos _
    have hu (i : ι) : y i ≤ cap B p i := by
      apply (Real.log_le_log_iff (h0 i) (cap_pos h hp i)).mp
      change score y i ≤ _
      rw [he]; exact hc i
    rw [← he] at hg
    obtain ⟨q,hq,hx⟩ := (loading_iff h hp).mpr ⟨h0,hu,(graph_iff h h0).mpr hg⟩
    exact ⟨q,hq,by rw [hx,he]⟩

theorem criterion (h : Regular B) (hp : Inside p) :
    Realizes B p ↔ Clean (routes (graph B)) ∧ Cuts (graph B) (ceiling B p) := by
  rw [← signed_iff _ _ (graph_paired h)]
  constructor
  · rintro ⟨_,q,hq⟩
    exact ⟨_,(log_lift h hp).mp ⟨q,hq,rfl⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨q,hq,_⟩ := (log_lift h hp).mpr hx
    exact ⟨hp,q,hq⟩

end Panel
