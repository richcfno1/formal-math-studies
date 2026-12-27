import Compulsory

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Clock

/-- Each slot permits a single move or a hold. Unused capacity expires. -/
structure Slot where
  up : ℝ
  down : ℝ
  hu : 0 ≤ up
  hd : 0 ≤ down

def allows (c : Slot) (x y : ℝ) := x - c.down ≤ y ∧ y ≤ x + c.up

inductive Legal : ℝ → List Slot → List ℝ → Prop
  | stop {x} : Legal x [] []
  | move {x y c cs w} (ha : allows c x y) (tail : Legal y cs w) : Legal x (c::cs) (y::w)

def budget (u : List Slot) (x y : ℝ) :=
  x - (u.map Slot.down).sum ≤ y ∧ y ≤ x + (u.map Slot.up).sum

inductive Pack : ℝ → List ℝ → List Slot → Prop
  | done {x c} : Pack x [] c
  | take {x z w u v} (hne : u ≠ []) (hb : budget u x z)
      (ht : Pack z w v) : Pack x (z::w) (u ++ v)

variable {x y z a : ℝ} {u v w : List ℝ} {c : Slot} {cs ds : List Slot}

theorem totals (u : List Slot) :
    0 ≤ (u.map Slot.down).sum ∧ 0 ≤ (u.map Slot.up).sum := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ⟨add_nonneg b.hd ih.1,add_nonneg b.hu ih.2⟩

theorem extra (ds : List Slot) (h : Pack x w cs) : Pack x w (ds ++ cs) := by
  cases h with
  | done => exact .done
  | @take x z w u v hn hb ht =>
    rw [← List.append_assoc]
    apply Pack.take _ _ ht
    · simp [hn]
    simp only [budget,List.map_append,List.sum_append]
    unfold budget at hb
    constructor <;> linarith [totals ds]

theorem cut (u : List ℝ) (h : Legal y cs (u ++ a :: v)) :
    ∃ p q, cs = p ++ q ∧ p ≠ [] ∧ budget p y a ∧ Legal a q v := by
  induction u generalizing y cs with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | @move x y c cs _ ha ht => exact ⟨[c],cs,rfl,by simp,by simpa [budget,allows] using ha,ht⟩
  | cons b u ih =>
    rw [List.cons_append] at h
    cases h with
    | @move x y c cs _ ha ht =>
      obtain ⟨p,q,rfl,_,hb,hq⟩ := ih ht
      refine ⟨c::p,q,rfl,by simp,?_,hq⟩
      simp only [budget,List.map_cons,List.sum_cons]
      unfold budget at hb
      unfold allows at ha
      constructor <;> linarith

theorem necessary (ht : Traces x w y v) (h : Legal y cs v) : Pack x w cs := by
  induction ht generalizing cs with
  | empty => exact .done
  | @block x z zs y a p q he _ ih =>
    obtain ⟨u,v,rfl,hn,hb,hv⟩ := cut p h
    refine .take hn ?_ (ih hv)
    unfold budget at hb ⊢
    rcases he with h|h <;> constructor <;> linarith [totals u]

def advance (c : Slot) (x z : ℝ) : ℝ := min (x+c.up) (max (x-c.down) z)

theorem holds (c : Slot) (x : ℝ) : allows c x x :=
  ⟨sub_le_self _ c.hd,le_add_of_nonneg_right c.hu⟩

theorem legal_step (c : Slot) (x z : ℝ) : allows c x (advance c x z) :=
  ⟨le_min ((holds c x).1.trans (holds c x).2) (le_max_left ..),min_le_left ..⟩

theorem between (c : Slot) (x z : ℝ) :
    (x ≤ advance c x z ∧ advance c x z ≤ z) ∨ (z ≤ advance c x z ∧ advance c x z ≤ x) := by
  have h := holds c x
  unfold advance
  rcases le_total x z with hw|hw
  · rw [max_eq_right (h.1.trans hw)]
    exact .inl ⟨le_min h.2 hw,min_le_right ..⟩
  · exact .inr ⟨le_min (hw.trans h.2) (le_max_right ..),
      (min_le_right ..).trans (max_le h.1 hw)⟩

end Clock
end Memory
