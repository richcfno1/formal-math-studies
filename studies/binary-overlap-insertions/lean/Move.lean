import BinaryWord

namespace Overlap

/-- The only preference needed by the general bound concerns the two ends. -/
def Step (w v : Word) : Prop :=
  Free v ∧ ∃ (p : ℕ) (a : Bool), p ≤ w.length ∧ v = ins w p a ∧
    ((p = 0 ∨ p = w.length) → a = true → ¬ Free (ins w p false))

/-- The journal algorithm takes the rightmost feasible gap, then the first feasible letter. -/
def Greedy (w v : Word) : Prop :=
  Free v ∧ ∃ (p : ℕ) (a : Bool), p ≤ w.length ∧ v = ins w p a ∧
    ∀ (q : ℕ) (b : Bool), q ≤ w.length → Free (ins w q b) →
      q ≤ p ∧ (q = p → a ≤ b)

theorem greedy_step {w v : Word} (h : Greedy w v) : Step w v := by
  obtain ⟨hv,p,a,hp,e,h⟩ := h
  refine ⟨hv,p,a,hp,e,fun _ ha hf => ?_⟩
  have le := (h p false hp hf).2 rfl
  rw [ha] at le
  contradiction

theorem step_length {w v : Word} (h : Step w v) : v.length = w.length+1 := by
  obtain ⟨_,p,a,_,rfl,_⟩ := h
  exact ins_length w p a

theorem step_reverse {w v : Word} (h : Step w v) : Step w.reverse v.reverse := by
  obtain ⟨hv,p,a,hp,rfl,choice⟩ := h
  refine ⟨free_reverse hv,w.length-p,a,by simp,ins_reverse a,?_⟩
  intro endpt ha hf
  rw [List.length_reverse] at endpt
  apply choice (by omega) ha
  rw [← ins_reverse] at hf
  exact reverse_free.mp hf

theorem insert_at {u v : Word} (a : Bool) : ins (u ++ v) u.length a = u ++ a::v := by
  simp [ins]

theorem insert_append {u v : Word} {p : ℕ} (a : Bool) (h : p ≤ u.length) :
    ins (u ++ v) p a = ins u p a ++ v := by
  simp [ins,List.take_append_of_le_length h,List.drop_append_of_le_length h]

theorem insert_front {w : Word} {p : ℕ} (a : Bool) {k : ℕ} (h : p ≤ k) :
    (ins w p a).take k = (ins (w.take k) p a).take k := by
  have hsmall : p ≤ (w.take k).length ∨ w.length ≤ k := by
    rw [List.length_take]
    omega
  rcases hsmall with hs|hs
  · by_cases hk : k ≤ w.length
    · have eq : ins w p a = ins (w.take k) p a ++ w.drop k := by
        rw [← insert_append a hs,List.take_append_drop]
      rw [eq,List.take_append_of_le_length (by rw [ins_length,List.length_take]; omega)]
    rw [List.take_of_length_le (show w.length ≤ k by omega)]
  rw [List.take_of_length_le hs]

theorem insert_prefix_free {w : Word} {p : ℕ} {a : Bool} (h : Free (ins w p a))
    {k : ℕ} (hp : p ≤ k) (hk : k ≤ w.length) : Free (ins (w.take k) p a) := by
  apply subfree h
  refine List.IsPrefix.isInfix ⟨w.drop k,?_⟩
  rw [← insert_append a (by rw [List.length_take];omega),List.take_append_drop]

theorem distant {w : Word} {p : ℕ} {a : Bool} {k : ℕ} (h : k ≤ p)
    (hp : p ≤ w.length) : (ins w p a).take k = w.take k := by
  rw [ins,List.take_append_of_le_length (by rw [List.length_take];omega),
      List.take_take,min_eq_left h]

end Overlap
