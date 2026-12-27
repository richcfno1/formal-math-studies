import Completion

/-!
# Deficits as coordinates on a plane

The map from row weights to unused vertex capacities is affine.
An equal margin per part is its only linear constraint.
-/

namespace PlanePack
open Finset
noncomputable section

variable {D V : Type} [Fintype D] [DecidableEq V]
  {q : ℕ} {F G H : Finset (D → V)} {x y : D → V} {i j : D} {v : V}
  {w : (D → V) → ℝ} {d : ℝ}

variable {a : D → V → ℝ}

def slack (F : Finset (D → V)) (w : (D → V) → ℝ) (i : D) (v : V) : ℝ :=
  1 - load F w i v

def Margin (F : Finset (D → V)) (a : D → V → ℝ) (d : ℝ) : Prop :=
  (∀ i v, v ∈ side F i → 0 ≤ a i v) ∧ ∀ i, ∑ v ∈ side F i, a i v = d

def recover (q : ℕ) (a : D → V → ℝ) (d : ℝ) (x : D → V) : ℝ :=
  (1+d-score a x)/q

def Hollow (F H : Finset (D → V)) (w : (D → V) → ℝ) : Prop :=
  Packing F w ∧ ∀ x ∈ H, w x = 0

def pad (H : Finset (D → V)) (w : (D → V) → ℝ) (x : D → V) : ℝ :=
  if x ∈ H then 0 else w x

theorem margin_load (hp : Plane q F) (hw : Packing F w) :
    Margin F (slack F w) (q-∑ x ∈ F, w x) := by
  refine ⟨fun i v _ => sub_nonneg.mpr (hw.2 i v),fun i => ?_⟩
  unfold slack
  rw [sum_sub_distrib,side_sum,sum_const,nsmul_eq_mul,plane_side hp,mul_one]

omit [Fintype D] in
theorem margin_cap (ha : Margin F a d) (i : D) (v : V) (hv : v ∈ side F i) :
    a i v ≤ d := by
  rw [← ha.2 i]
  exact single_le_sum (ha.1 i) hv

theorem local_stability (hp : Plane q F) (hw : Packing F w) (hx : x ∈ F) :
    let d := q-∑ y ∈ F, w y
    1-q*d ≤ q*w x ∧ q*w x ≤ 1+d := by
  refine ⟨?_,weight_cap hp.1 hw hx⟩
  have hm := margin_load hp hw
  have he := sum_le_sum (s := univ) fun i _ => margin_cap hm i (x i) (in_side hx i)
  unfold slack at he
  rw [slack_row hp.1 hx,sum_const,nsmul_eq_mul,card_univ,dimension hp.1] at he
  linarith

theorem recovery (hp : Plane q F) (w : (D → V) → ℝ) (hx : x ∈ F) :
    recover q (slack F w) (q-∑ y ∈ F, w y) x = w x := by
  rw [recover,score]
  unfold slack
  rw [slack_row hp.1 hx,div_eq_iff (order_pos hp.1).ne']
  ring

theorem slice_score (hp : Plane q F) (ha : Margin F a d) (hv : v ∈ side F i) :
    ∑ x ∈ slice F i v, score a x = q*a i v + q*d := by
  classical
  have h1 (j : D) :
      ∑ x ∈ slice F i v, a j (x j) = d + if i=j then q*a i v-d else 0 := by
    by_cases he : i=j
    · subst j
      have hg : ((slice F i v).card:ℝ)=q := regular hp hv
      rw [sum_congr rfl (show ∀ x ∈ slice F i v, a i (x i)=a i v from
        fun x hx => congrArg (a i) (mem_slice.mp hx).2),sum_const,nsmul_eq_mul,
        hg,ite_eq_left rfl]
      ring
    · rw [slice_total hp hv he,ha.2,ite_eq_right he,add_zero]
  unfold score
  rw [sum_comm]
  simp_rw [h1]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i),
    sum_const,nsmul_eq_mul,card_univ,dimension hp.1]
  ring

theorem recovered_load (hp : Plane q F) (ha : Margin F a d) (hv : v ∈ side F i) :
    load F (recover q a d) i v = 1-a i v := by
  have hg : ((slice F i v).card:ℝ)=q := regular hp hv
  unfold load recover
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,sum_sub_distrib,sum_const,nsmul_eq_mul,hg,slice_score hp ha hv,
    div_eq_iff (order_pos hp.1).ne']
  ring

theorem recovered_total (hp : Plane q F) (ha : Margin F a d) :
    ∑ x ∈ F, recover q a d x = q-d := by
  obtain ⟨i⟩ := some_part hp.1
  rw [← side_sum F _ i,sum_congr rfl (fun _ hv => recovered_load hp ha hv),
    sum_sub_distrib,ha.2,sum_const,nsmul_eq_mul,plane_side hp,mul_one]

theorem recovered_packing (hp : Plane q F) (ha : Margin F a d)
    (hb : ∀ x ∈ F, score a x ≤ 1+d) : Packing F (recover q a d) := by
  refine ⟨fun x hx => div_nonneg (sub_nonneg.mpr (hb x hx)) (order_pos hp.1).le,
    fun i v => ?_⟩
  by_cases h : v ∈ side F i
  · rw [recovered_load hp ha h]
    linarith [ha.1 i v h]
  · have he : slice F i v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact h ((mem_slice.mp hx).2 ▸ in_side (mem_slice.mp hx).1 i)
    simp [load,he]

theorem erase_total (w : (D → V) → ℝ) (F H : Finset (D → V)) :
    ∑ x ∈ F, pad H w x = ∑ x ∈ F \ H, w x := by
  have he : F \ H = F.filter (fun x => x ∉ H) := by ext; simp
  rw [he,sum_filter]
  simp [pad]

theorem erase_load (w : (D → V) → ℝ) (F H : Finset (D → V)) (i : D) (v : V) :
    load F (pad H w) i v = load (F \ H) w i v := by
  rw [load,erase_total,load]
  congr 1
  ext
  simp [and_assoc,and_comm]

theorem pad_hollow (hw : Packing (F \ H) w) : Hollow F H (pad H w) := by
  refine ⟨⟨fun x hx => ?_,fun i v => by rw [erase_load]; exact hw.2 _ _⟩,
    fun x hx => by simp [pad,hx]⟩
  unfold pad
  split
  · exact le_rfl
  · rename_i hn
    exact hw.1 x (mem_sdiff.mpr ⟨hx,hn⟩)

theorem hollow_pad (hw : Hollow F H w) : pad H w = w := by
  funext x
  unfold pad
  split
  · exact (hw.2 x ‹_›).symm
  · rfl

theorem restrict_hollow (hw : Hollow F H w) :
    Packing (F \ H) w ∧ ∑ x ∈ F \ H, w x = ∑ x ∈ F, w x := by
  refine ⟨⟨fun x hx => hw.1.1 x (mem_sdiff.mp hx).1,fun i v => ?_⟩,?_⟩
  · rw [← erase_load,hollow_pad hw]
    exact hw.1.2 i v
  · rw [← erase_total,hollow_pad hw]

theorem hollow_scores (hp : Plane q F) (hs : H ⊆ F) (hw : Hollow F H w) (x) (hx : x ∈ H) :
    score (slack F w) x = 1 + (q-∑ y ∈ F, w y) := by
  unfold score slack
  rw [slack_row hp.1 (hs hx),hw.2 x hx,mul_zero,sub_zero]

end
end PlanePack
