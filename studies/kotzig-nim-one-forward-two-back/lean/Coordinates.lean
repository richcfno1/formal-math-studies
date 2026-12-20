import Ring

namespace Kotzig
open Finset
noncomputable section
open scoped Classical

variable {n m a b k d : ℕ} {w v : List Bool}

variable {i j : ℕ} {U : Finset ℕ}

/-- Boolean entry t records the vertex t+1 clockwise from i. -/
structure View (n i : ℕ) (U : Finset ℕ) (w : List Bool) : Prop where
  length : w.length+1 = n
  inside : i < n
  used : i ∉ U
  reads : ∀ t, t < w.length → ((i+(t+1))%n ∈ U ↔ w[t]? = some true)

theorem jump_ne (h : i < n) (a : 0 < d) (l : d < n) : (i+d)%n ≠ i := by
  by_cases k : i+d < n
  · rw [Nat.mod_eq_of_lt k]; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem View.move (h : View n i U w) (e : Shift d w v) : (i+d)%n ∈ U := by
  obtain ⟨L,R,rfl,rfl,_⟩ := e
  apply (h.reads L.length (by simp)).mpr
  rw [List.getElem?_append_right (by omega)]
  simp

theorem View.available (h : View n i U w) (a : 0 < d) (l : d < n)
    (e : (i+d)%n ∈ U) : ∃ v, Shift d w v := by
  have g : d-1 < w.length := by have := h.length; omega
  have m := (h.reads _ g).mp (by rwa [show d-1+1=d by omega])
  obtain ⟨_,b⟩ := List.getElem?_eq_some_iff.mp m
  refine ⟨_,w.take (d-1),w.drop (d-1+1), by simp; omega, ?_,rfl⟩
  have := List.take_append_drop (d-1) w
  rw [List.drop_eq_getElem_cons g,b] at this
  exact this.symm

theorem View.after (h : View n i U w) (e : Shift d w v) :
    View n ((i+d)%n) (U.erase ((i+d)%n)) v := by
  have sz := e.len
  obtain ⟨L,R,rfl,rfl,rfl⟩ := e
  have s := h.length
  simp only [List.length_append,List.length_cons] at s sz
  have ji := Nat.mod_lt (i+(L.length+1)) (show 0 < n by omega)
  refine ⟨by simp only [List.length_append,List.length_cons]; omega, ji, notMem_erase _ _, ?_⟩
  intro t ht
  simp only [List.length_append,List.length_cons] at ht
  rw [mem_erase, and_iff_right (jump_ne ji (by omega) (by omega)), Nat.mod_add_mod]
  rcases Nat.lt_trichotomy t R.length with lt | eq | gt
  · rw [List.getElem?_append_left lt,
      show i+(L.length+1)+(t+1) = i+((L.length+t+1)+1) by omega,
      h.reads _ (by simp only [List.length_append,List.length_cons];omega),
      List.getElem?_append_right (by omega),
      show L.length+t+1-L.length = t+1 by omega,List.getElem?_cons_succ]
  · rw [eq,List.getElem?_append_right (by omega), Nat.sub_self,
      show i+(L.length+1)+(R.length+1) = i+n by omega, Nat.add_mod_right,Nat.mod_eq_of_lt h.inside]
    simp [h.used]
  · let k := t - R.length - 1
    have l : k < L.length := by unfold k; omega
    rw [List.getElem?_append_right (by omega),
      show t-R.length = k+1 by unfold k; omega,List.getElem?_cons_succ,
      show i+(L.length+1)+(t+1) = i+(k+1)+n by unfold k; omega,Nat.add_mod_right,
      h.reads _ (by simp only [List.length_append,List.length_cons];omega),
      List.getElem?_append_left l]

theorem view_start (h : 1 ≤ n) :
    View n 0 ((range n).erase 0) (List.replicate (n-1) true) := by
  refine ⟨by simp; omega, h, by simp, ?_⟩
  intro t l
  rw [List.length_replicate] at l
  have := show t+1<n by omega
  simp [l,Nat.mod_eq_of_lt this,this]

def WordP (a b : ℕ) (w : List Bool) : Prop :=
  ∀ d, d = a ∨ d = b → ∀ v, Shift d w v → ¬ WordP a b v
termination_by w.count true
decreasing_by exact Shift.lt (by assumption)

theorem equivalent (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    {i : ℕ} {U : Finset ℕ} {w : List Bool} (h : View n i U w) :
    Lost n a b i U ↔ WordP a b w := by
  rw [Lost,WordP]
  constructor
  · intro l d hd v e f
    refine l ((i+d)%n) ⟨h.move e,?_⟩ ((equivalent ha hb (h.after e)).mpr f)
    rcases hd with rfl | rfl <;> simp
  · intro l j u f
    have hx : ∃ d, (d = a ∨ d = b) ∧ j = (i+d)%n := by
      rcases u.2 with e | e
      · exact ⟨_,.inl rfl,e⟩
      · exact ⟨_,.inr rfl,e⟩
    obtain ⟨d,hd,rfl⟩ := hx
    obtain ⟨v,e⟩ := h.available (d := d) (by omega) (by omega) u.1
    exact l d hd v e ((equivalent ha hb (h.after e)).mp f)
termination_by w.count true
decreasing_by all_goals exact Shift.lt e

theorem starts (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n) :
    Gamma a b n ↔ WordP a b (List.replicate (n-1) true) :=
  equivalent ha hb (view_start (by omega))

theorem reverse_p (ha : a < n) (hb : b < n)
    {w : List Bool} (l : w.length+1 = n) :
    WordP a b w ↔ WordP (n-b) (n-a) w.reverse := by
  rw [WordP, WordP.eq_1 (n-b) (n-a) w.reverse]
  constructor
  · intro h d u v e f
    have i : Shift (n-d) w v.reverse := by simpa [l] using e.reverse
    have m := (reverse_p ha hb (w := v.reverse) (by simp [e.len,l])).mpr
    exact h _ (by omega) _ i (m (by simpa using f))
  · intro h d u v e f
    exact h _ (by omega) _ e.reverse ((reverse_p ha hb (w := v) (by rw [e.len,l])).mp f)
termination_by w.count true
decreasing_by
  · simp only [List.count_reverse]; simpa using e.lt
  · exact e.lt

theorem adjacent_p {w : List Bool} (h : w.length-1 = b) :
    WordP 1 b w ↔ P w := by
  rw [WordP, p_iff]
  constructor
  · intro H v e f
    have m := (adjacent_p (w := v) (by rw [e.elim Shift.len Shift.len,h])).mpr f
    unfold Step at e
    rw [h] at e
    exact e.elim (fun i => H _ (.inl rfl) _ i m) (fun i => H _ (.inr rfl) _ i m)
  · intro H d u v e f
    refine H v ?_ ((adjacent_p (w := v) (by rw [e.len,h])).mp f)
    unfold Step
    rw [h]
    rcases u with rfl | rfl
    · exact .inl e
    · exact .inr e
termination_by w.count true
decreasing_by
  · exact e.lt
  · exact e.lt

end
end Kotzig
