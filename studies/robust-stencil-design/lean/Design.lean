import Convex

/-! Independent multiplicative position error, observed before reconstruction. -/

noncomputable section
namespace Stencil
open Finset

def RangeOK (q : ℝ) : Prop := 0 < q ∧ q ≤ 1

def Jitter {I : Type*} (q : ℝ) : Set (Nodes I) := Set.Icc (fun _ => q) (fun _ => 1)

def realize {I : Type*} (x m : Nodes I) : Nodes I := fun i => m i * x i

def corner {I : Type*} (q : ℝ) (e : I → Bool) : Nodes I :=
  fun i => if e i then q else 1

def Design {I : Type*} [LinearOrder I] (q L : ℝ) (h : I) : Set (Nodes I) :=
  {x | x h = L ∧ (∀ i, L ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, i < j → x i < q*x j}

variable {I : Type*} [LinearOrder I]
variable {x y m : Nodes I} {q L : ℝ} {h : I}

omit [LinearOrder I] in
theorem corner_mem (hq : RangeOK q) (e : I → Bool) : corner q e ∈ Jitter q := by
  constructor
  · intro i
    change q ≤ corner q e i
    unfold corner
    split <;> first | exact le_rfl | exact hq.2
  intro i
  change corner q e i ≤ 1
  unfold corner
  split <;> first | exact hq.2 | exact le_rfl

theorem physical (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hm : m ∈ Jitter q) : Grid (realize x m) := by
  have hp (i : I) := hL.trans_le (hx.2.1 i).1
  have hb (i : I) : realize x m i ≤ x i := mul_le_of_le_one_left (hp i).le (hm.2 i)
  have ha (i : I) : q*x i ≤ realize x m i := mul_le_mul_of_nonneg_right (hm.1 i) (hp i).le
  constructor
  · exact fun i j hij => lt_of_le_of_lt (hb i) (lt_of_lt_of_le (hx.2.2 i j hij) (ha j))
  exact fun i => ⟨(mul_pos hq.1 (hp i)).trans_le (ha i),(hb i).trans (hx.2.1 i).2⟩

theorem midpoint_design (hq : RangeOK q) (hL : 0 < L)
    (hx : x ∈ Design q L h) (hy : y ∈ Design q L h) : middle x y ∈ Design q L h := by
  have hp (i : I) := hL.trans_le (hx.2.1 i).1
  have hr (i : I) := hL.trans_le (hy.2.1 i).1
  refine ⟨by rw [middle,hx.1,hy.1,gm_self hL.le],?_,?_⟩
  · intro i
    exact ⟨(gm_self hL.le).symm.le.trans
      (gm_mono hL.le hL.le (hx.2.1 i).1 (hy.2.1 i).1),
      gm_cap (hp i).le (hr i).le (hx.2.1 i).2 (hy.2.1 i).2⟩
  intro i j hij
  exact (gm_strict (hp i) (hr i) (hx.2.2 _ _ hij) (hy.2.2 _ _ hij)).trans_eq
    (gm_scale hq.1.le)

omit [LinearOrder I] in
theorem realize_middle (hq : RangeOK q) (hm : m ∈ Jitter q) (x y : Nodes I) :
    realize (middle x y) m = middle (realize x m) (realize y m) := by
  funext i
  exact (gm_scale (hq.1.le.trans (hm.1 i))).symm

variable [Fintype I]

def worst (k : ℕ) (q : ℝ) (x : Nodes I) : ℝ :=
  univ.sup' univ_nonempty (fun e : I → Bool => cost k (realize x (corner q e)))

theorem choose_corner (k : ℕ) (q : ℝ) (x : Nodes I) :
    ∃ e : I → Bool, worst k q x = cost k (realize x (corner q e)) := by
  obtain ⟨e,_,he⟩ := exists_mem_eq_sup' (univ_nonempty (α := I → Bool))
    (fun e => cost k (realize x (corner q e)))
  exact ⟨e,he⟩

theorem corner_cost (k : ℕ) (q : ℝ) (x : Nodes I) (e : I → Bool) :
    cost k (realize x (corner q e)) ≤ worst k q x :=
  le_sup' (fun e => cost k (realize x (corner q e))) (mem_univ e)

theorem continuous_cost {X : Type*} [TopologicalSpace X] {f : X → Nodes I} {S : Set X}
    (k : ℕ) (hf : ∀ i, ContinuousOn (fun a => f a i) S)
    (hg : ∀ a ∈ S, Grid (f a)) : ContinuousOn (fun a => cost k (f a)) S := by
  unfold cost row term
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro s _
  apply ContinuousOn.div _ _ (fun a ha => (den_pos (hg a ha) i).ne')
  · exact continuousOn_finsetProd _ fun i _ => hf i
  exact continuousOn_finsetProd _ fun j _ => ((hf i).sub (hf j)).abs

theorem continuous_worst (hq : RangeOK q) (hL : 0 < L) (h : I) (k : ℕ) :
    ContinuousOn (worst k q) (Design q L h) := by
  apply ContinuousOn.finset_sup'_apply
  intro e _
  exact continuous_cost (f := fun x => realize x (corner q e)) k
    (fun i => (continuous_const.mul (continuous_apply i)).continuousOn)
    (fun _ hx => physical hq hL hx (corner_mem hq e))

end Stencil
