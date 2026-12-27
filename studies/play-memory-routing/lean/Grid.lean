import Feasible

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Grid

open Clock

def whole (x : ℝ) := ∃ k : ℤ, x = k

def snap (t x : ℝ) : ℝ := ⌊x⌋ + if t ≤ Int.fract x then 1 else 0

theorem integral (t x : ℝ) : whole (snap t x) := by
  unfold snap
  split
  · exact ⟨⌊x⌋+1,by push_cast; rfl⟩
  exact ⟨⌊x⌋,by rw [add_zero]⟩

theorem monotone (t : ℝ) : Monotone (snap t) := by
  intro x y h
  unfold snap
  rcases (Int.floor_mono h).eq_or_lt with he|he
  · have hf : Int.fract x ≤ Int.fract y := by
      unfold Int.fract
      rw [he]
      exact sub_le_sub_right h _
    rw [he]
    split <;> split <;> linarith
  have hh : (⌊x⌋:ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_of_lt he
  split <;> split <;> linarith

theorem translate (t x : ℝ) {a : ℝ} (ha : whole a) :
    snap t (x+a) = snap t x + a := by
  obtain ⟨k,rfl⟩ := ha
  rw [snap,Int.floor_add_intCast,Int.fract_add_intCast,Int.cast_add,snap]
  ring

theorem subtract (t x : ℝ) {a : ℝ} (ha : whole a) :
    snap t (x-a) = snap t x - a := by
  obtain ⟨k,rfl⟩ := ha
  rw [sub_eq_add_neg,translate t _ (show whole (-(k:ℝ)) from ⟨-k,by simp⟩),sub_eq_add_neg]

theorem fixed {t x : ℝ} (ht : 0 < t) (hx : whole x) : snap t x = x := by
  obtain ⟨k,rfl⟩ := hx
  simp [snap,ht.not_ge]

theorem commute (R : Bank ι) (hr : ∀ i, whole (R.r i)) (p : ι → ℝ) (t x : ℝ) :
    snap t ∘ R.step p x = R.step (snap t ∘ p) (snap t x) := by
  ext i
  simp only [Function.comp_apply,Bank.step,(monotone t).map_min,(monotone t).map_max,
    translate t x (hr i),subtract t x (hr i)]

theorem propagate (R : Bank ι) (hr : ∀ i, whole (R.r i)) (t : ℝ) (p : ι → ℝ) (w : List ℝ) :
    snap t ∘ R.run p w = R.run (snap t ∘ p) (w.map (snap t)) := by
  induction w generalizing p with
  | nil => rfl
  | cons x _ ih =>
    rw [R.cons,List.map_cons,R.cons,ih,commute R hr]

theorem run (R : Bank ι) (hr : ∀ i, whole (R.r i)) {t : ℝ} (ht : 0 < t)
    (p : ι → ℝ) (hp : ∀ i, whole (p i)) (w : List ℝ) (i : ι) :
    R.run p (w.map (snap t)) i = snap t (R.run p w i) := by
  have h : snap t ∘ p = p := funext fun i => fixed ht (hp i)
  have e := propagate R hr t p w
  rw [h] at e
  exact congrFun e.symm i

def lattice (cs : List Slot) : Prop := ∀ c ∈ cs, whole c.up ∧ whole c.down

theorem legal {x : ℝ} {cs : List Slot} {w : List ℝ} (hc : lattice cs)
    (hw : Legal x cs w) (t : ℝ) : Legal (snap t x) cs (w.map (snap t)) := by
  induction hw with
  | stop => exact .stop
  | @move x y c cs w ha _ ih =>
    obtain ⟨hu,hd⟩ := hc c (by simp)
    apply Legal.move _ (ih fun a h => hc a (by simp [h]))
    unfold allows
    rw [← subtract _ _ hd,← translate _ _ hu]
    exact ⟨monotone t ha.1,monotone t ha.2⟩

end Grid
end Memory
