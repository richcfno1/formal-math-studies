import Board
import Sweep

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

def Heading (rev : Bool) (p q : Cell) :=
  q = if rev then (p.1+1,p.2) else (p.1,p.2+1)

inductive Line (rev : Bool) : Board → Cell → Board → Prop where
  | stop {D p} : Source D p → Line rev D p (D.erase p)
  | step {D p q E} : Source D p → Heading rev p q → Line rev (D.erase p) q E → Line rev D p E

variable {D E : Board} {p q r : Cell} {n x m i y : ℕ} {rev : Bool}

theorem heading_arc (h : Heading rev p q) : Arc p q := by
  cases rev
  · exact Or.inr h
  · exact Or.inl h

theorem Line.strip (h : Line rev D p E) : Strip D p E := by
  induction h with
  | stop hp => exact Strip.stop hp
  | step hp ha _ ih => exact Strip.step hp (heading_arc ha) ih

theorem Line.source (h : Line rev D p E) : Source D p := by
  cases h <;> assumption

theorem no_turn (hp : Source (board n x) p) (hq : Heading rev p q) (ha : Arc q r)
    (hr : Source (((board n x).erase p).erase q) r) : Heading rev q r := by
  obtain ⟨_,hr'⟩ := Finset.mem_erase.mp hr.1
  have h := (mem_board.mp (Finset.mem_erase.mp hr').2).1
  cases rev
  · change q = (p.1,p.2+1) at hq
    subst q
    rcases ha with rfl|rfl
    · exfalso
      apply hr.2 (p.1+1,p.2)
      · unfold level at h; simp only at h
        simp [Prod.ext_iff,lower_right hp.1 (by omega)]
      exact Or.inr rfl
    · rfl
  · change q = (p.1+1,p.2) at hq
    subst q
    rcases ha with rfl|rfl
    · rfl
    · exfalso
      apply hr.2 (p.1,p.2+1)
      · unfold level at h; simp only at h
        simp [Prod.ext_iff,lower_left hp.1 (by omega)]
      exact Or.inl rfl

theorem straight (h : Strip D p E) (he : D = board n x) (hx : Valid n x) :
    ∃ b, Line b D p E := by
  induction h generalizing x with
  | stop hp => exact ⟨true,Line.stop hp⟩
  | @step D p q E hp ha _ ih =>
    subst D
    obtain ⟨b,hb⟩ := ih (erase_source hx hp) (valid_erase hx hp)
    have : ∃ c, Heading c p q := by
      rcases ha with ha|ha
      · exact ⟨true,ha⟩
      · exact ⟨false,ha⟩
    obtain ⟨c,hc⟩ := this
    refine ⟨c,Line.step hp hc ?_⟩
    cases hb with
    | stop hq => exact Line.stop hq
    | @step _ _ r _ hq hr ht =>
      have h' := no_turn hp hc (heading_arc hr) ht.source
      have bc : b = c := by
        cases b <;> cases c <;> simp_all [Heading]
      subst b
      exact Line.step hq hr ht

def starts (n : ℕ) (rev : Bool) (p : Cell) :=
  if rev then 2*n - col n p else col n p

theorem start_bounds (rev : Bool) (h : level p < n) :
    0 < starts n rev p ∧ starts n rev p ≤ 2*n-1 := by
  have := col_bounds h
  unfold starts; split <;> omega

theorem start_idx (m : ℕ) (b : Bool) (h : starts n b p = m+1) (hp : level p < n) :
    col n p - 1 = idx (2*n) b m := by
  have := col_bounds hp
  cases b <;> simp [starts,idx] at * <;> omega

theorem start_step (_hp : level p < n) (hq : level q < n) (ha : Heading rev p q) :
    starts n rev p = starts n rev q + 1 := by
  unfold level at hq
  cases rev <;> simp [Heading] at ha <;> subst q <;> simp [starts,col] at * <;> omega

theorem trace_of_line (h : Line rev D p E) (he : D = board n x) (hx : Valid n x) :
    ∃ y, Valid n y ∧ E = board n y ∧ Trace (2*n) rev (starts n rev p) x y := by
  induction h generalizing x with
  | @stop D p hp =>
    subst D
    refine ⟨_,valid_erase hx hp,erase_source hx hp,?_⟩
    have ht := (mem_board.mp hp.1).1
    obtain ⟨hm,_⟩ := start_bounds rev ht
    cases e : starts n rev p with
    | zero => omega
    | succ m =>
      rw [Trace, ← start_idx m rev e ht]
      exact ⟨(corner_of_source hx hp).1, Or.inl rfl⟩
  | @step D p q E hp ha hq ih =>
    subst D
    obtain ⟨y,hy,he,ht⟩ := ih (erase_source hx hp) (valid_erase hx hp)
    refine ⟨y,hy,he,?_⟩
    have a := (mem_board.mp hp.1).1
    have b := (mem_board.mp (Finset.mem_erase.mp hq.source.1).2).1
    have e := start_step a b ha
    rw [e, Trace, ← start_idx _ rev e a]
    exact ⟨(corner_of_source hx hp).1,Or.inr ht⟩

theorem trace_rank (h : Trace (2*n) rev m x y) (hm : m ≤ 2*n-1) (j : ℕ) :
    rank x j ≤ rank y j := by
  induction m generalizing x with
  | zero => simp [Trace] at h
  | succ m ih =>
    rw [Trace] at h
    obtain ⟨hp,h'⟩ := h
    have e : rank x j ≤ rank (cut x (idx (2*n) rev m)) j := by
      rw [cut_rank hp]; omega
    rcases h' with rfl|h'
    · exact e
    · exact e.trans (ih h' (by omega))

theorem valid_next (hx : Valid n x) (hy : Valid n y) (hm : m+1 ≤ 2*n-1)
    (hp : Peak x (idx (2*n) rev m))
    (h : cut x (idx (2*n) rev m) = y ∨ Trace (2*n) rev m (cut x (idx (2*n) rev m)) y) :
    Valid n (cut x (idx (2*n) rev m)) := by
  have hi : idx (2*n) rev m+2 ≤ 2*n := by unfold idx; split <;> omega
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx.1,?_,?_⟩
  · rw [cut_rank hp,ite_eq_right (by omega),Nat.add_zero,hx.2.1]
  intro j hj
  rcases h with rfl|h
  · exact hy.2.2 j hj
  have := trace_rank h (by omega) j
  have := hy.2.2 j hj
  omega

theorem heading_after (hx : Valid n x) (hp : Source (board n x) p)
    (he : col n p = i+1) (hc : Valid n (cut x i)) (hq : Source (board n (cut x i)) q)
    (ha : starts n rev p = starts n rev q + 1) : Heading rev p q := by
  have lp := (mem_board.mp hp.1).1
  have lq := (mem_board.mp hq.1).1
  obtain ⟨h₀,h₁⟩ := corner_of_source hx hp
  rw [he] at h₀ h₁
  change Peak x i at h₀
  have h₂ := (corner_of_source hc hq).2
  rw [cut_rank h₀] at h₂
  have a : rank x i = p.1 := by simpa [rank,h₀.1] using h₁
  have b : rank x (i+1+1) = p.1+1 := by rw [rank,h₁,h₀.2]; rfl
  have ep := col_bounds lp
  have eq := col_bounds lq
  cases rev
  · simp [starts] at ha
    rw [show col n q = i by omega,a] at h₂
    unfold level col at *
    simp [Heading,Prod.ext_iff] at *
    omega
  · simp [starts] at ha
    rw [show col n q = i+1+1 by omega,b] at h₂
    unfold level col at *
    simp [Heading,Prod.ext_iff] at *
    omega

theorem line_of_trace (hx : Valid n x) (hy : Valid n y)
    (hm : m ≤ 2*n-1) (h : Trace (2*n) rev m x y) :
    ∃ p, starts n rev p = m ∧ Line rev (board n x) p (board n y) := by
  induction m generalizing x with
  | zero => simp [Trace] at h
  | succ m ih =>
    rw [Trace] at h
    obtain ⟨hp,h'⟩ := h
    have hc := valid_next hx hy hm hp h'
    have hi : idx (2*n) rev m+2 ≤ 2*n := by unfold idx; split <;> omega
    obtain ⟨p,hs,he⟩ := exists_source hx hi hp hc
    have ha : starts n rev p = m+1 := by
      cases rev <;> simp [starts,he,idx]; omega
    have e := erase_source hx hs
    rw [he,Nat.add_sub_cancel] at e
    refine ⟨p,ha,?_⟩
    rcases h' with rfl|h'
    · rw [← e]
      exact Line.stop hs
    · obtain ⟨q,hq,ht⟩ := ih hc (by omega) h'
      have hb := heading_after (rev:=rev) hx hs he hc ht.source (by omega)
      exact Line.step hs hb (by rw [e]; exact ht)

theorem move_code (hx : Valid n x) :
    Move (board n x) E ↔
      ∃ y, reaches (2*n) x y ∧ Valid n y ∧ E = board n y := by
  rw [move_iff]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨b,hb⟩ := straight h rfl hx
    obtain ⟨y,hy,he,ht⟩ := trace_of_line hb rfl hx
    have hs := (start_bounds b (mem_board.mp hb.source.1).1).2
    exact ⟨y,⟨b,_,hs,ht⟩,hy,he⟩
  · rintro ⟨y,⟨b,m,hm,h⟩,hy,rfl⟩
    obtain ⟨p,_,hs⟩ := line_of_trace hx hy hm h
    exact ⟨p,hs.strip⟩

end
end Pyramid
