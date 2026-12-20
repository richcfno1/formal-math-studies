import LocalRules

namespace Overlap

def ends (w : Word) := front w + front w.reverse

theorem ends_reverse (w : Word) : ends w.reverse = ends w := by
  simp [ends, Nat.add_comm]

theorem ends_le {w : Word} (hw : Free w) (h : 28 ≤ w.length) : ends w ≤ 64 :=
  Nat.add_le_add (front_le hw (by omega))
    (front_le (free_reverse hw) (by rw [List.length_reverse];omega))

theorem left_down {w : Word} {p : ℕ} {a : Bool} (hw : Free w)
    (hl : 28 ≤ w.length) (hp : p < 5) (hf : Free (ins w p a))
    (choose : p = 0 → a = true → ¬ Free (ins w p false)) :
    ends (ins w p a) < ends w := by
  have up := front_down hw (by omega) hp hf choose
  have fixed : front (ins w p a).reverse = front w.reverse := by
    unfold front
    rw [ins_reverse,distant (by omega) (by simp)]
  unfold ends
  omega

theorem ends_down {w v : Word} (hw : Free w) (h : Step w v) (hl : 28 ≤ w.length) :
    ends v < ends w := by
  obtain ⟨hf,p,a,hp,rfl,choose⟩ := h
  rcases near_end hw hf with left|right
  · exact left_down hw hl left hf (fun he => choose (Or.inl he))
  rw [← ends_reverse (ins w p a),← ends_reverse w, ins_reverse]
  have rv : Free (ins w.reverse (w.length-p) a) := by
    rw [← ins_reverse]
    exact free_reverse hf
  apply left_down (free_reverse hw) (by simpa using hl) right rv
  intro e ha bad
  rw [← ins_reverse] at bad
  exact choose (Or.inr (by omega)) ha (reverse_free.mp bad)

/-- Before the two windows are insulated from opposite moves, reserve the whole budget. -/
def potential (w : Word) :=
  if 28 ≤ w.length then ends w else 28 - w.length + 64

theorem potential_le {w : Word} (hw : Free w) : potential w ≤ 92 := by
  unfold potential
  split
  · exact (ends_le hw (by assumption)).trans (by decide)
  · omega

theorem potential_down {w v : Word} (hw : Free w) (h : Step w v) :
    potential v < potential w := by
  have len := step_length h
  unfold potential
  by_cases large : 28 ≤ w.length
  · rw [ite_eq_left large,ite_eq_left (show 28 ≤ v.length by omega)]
    exact ends_down hw h large
  rw [ite_eq_right large]
  split
  · have := ends_le h.1 (by assumption)
    omega
  · omega

def Run (R : Word → Word → Prop) (u : ℕ → Word) (n : ℕ) : Prop :=
  Free (u 0) ∧ ∀ i < n, R (u i) (u (i+1))

theorem run_decrease {u : ℕ → Word} {n : ℕ} (h : Run Step u n) :
    Free (u n) ∧ potential (u n) + n ≤ potential (u 0) := by
  induction n with
  | zero => exact ⟨h.1,le_rfl⟩
  | succ n ih =>
    have s := h.2 n (by omega)
    obtain ⟨hw,dec⟩ := ih ⟨h.1,fun i hi => h.2 i (by omega)⟩
    have d := potential_down hw s
    exact ⟨s.1,by omega⟩

theorem steps_le {u : ℕ → Word} {n : ℕ} (h : Run Step u n) : n ≤ 92 := by
  have := (run_decrease h).2.trans (potential_le h.1)
  omega

theorem large_steps_le {u : ℕ → Word} {n : ℕ} (h : Run Step u n)
    (hl : 28 ≤ (u 0).length) : n ≤ 64 := by
  have he : potential (u 0) ≤ 64 := by rw [potential,ite_eq_left hl]; exact ends_le h.1 hl
  have := (run_decrease h).2.trans he
  omega

theorem greedy_bound {u : ℕ → Word} {n : ℕ} (h : Run Greedy u n) : n ≤ 92 :=
  steps_le (u := u) ⟨h.1,fun i hi => greedy_step (h.2 i hi)⟩

def Infinite (w : Word) : Prop :=
  ∃ u : ℕ → Word, u 0 = w ∧ ∀ i, Greedy (u i) (u (i+1))

theorem no_infinite {w : Word} (hw : Free w) : ¬ Infinite w := by
  rintro ⟨u,rfl,h⟩
  have bad := greedy_bound (n := 93) (u := u) ⟨hw,fun i _ => h i⟩
  omega

end Overlap
