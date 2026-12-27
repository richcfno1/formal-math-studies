import Calendar

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Clock
variable {x y z a : ℝ} {u v w : List ℝ} {c : Slot} {cs ds : List Slot}

theorem split_pack (h : Pack x (z::w) cs) :
    ∃ u v, cs = u ++ v ∧ u ≠ [] ∧ budget u x z ∧ Pack z w v := by
  cases h with
  | take hn hb ht => exact ⟨_,_,rfl,hn,hb,ht⟩

theorem unused (h : Pack x w []) : w = [] := by
  cases w with
  | nil => rfl
  | cons a w =>
    obtain ⟨u,v,he,hn,_⟩ := split_pack h
    exact False.elim (hn (List.append_eq_nil_iff.mp he.symm).1)

theorem complete_iff : advance c x z = z ↔ allows c x z := by
  constructor
  · intro h
    exact h ▸ legal_step c x z
  · intro h
    rw [advance,max_eq_right h.1,min_eq_right h.2]

theorem residual (h : budget (c::cs) x z) :
    budget cs (advance c x z) z := by
  simp only [budget,List.map_cons,List.sum_cons] at h
  have h0 := holds c x
  unfold advance budget
  rcases le_total z (x-c.down) with a|a
  · rw [max_eq_left a,min_eq_right (h0.1.trans h0.2)]
    constructor <;> linarith [totals cs]
  rw [max_eq_right a]
  rcases le_total z (x+c.up) with b|b
  · rw [min_eq_right b]
    constructor <;> linarith [totals cs]
  rw [min_eq_left b]
  constructor <;> linarith [totals cs]

theorem join_budget (ha : allows c x y) (h : budget cs y z) : budget (c::cs) x z := by
  simp only [budget,List.map_cons,List.sum_cons]
  unfold allows at ha
  unfold budget at h
  constructor <;> linarith

theorem earliest :
    Pack x (z::w) (c::cs) ↔
      if advance c x z = z then Pack z w cs else Pack (advance c x z) (z::w) cs := by
  constructor
  · intro h
    obtain ⟨u,v,he,hn,hb,ht⟩ := split_pack h
    cases u with
    | nil => exact False.elim (hn rfl)
    | cons a u =>
      rw [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      split
      · exact extra u ht
      rename_i hne
      apply Pack.take _ (residual hb) ht
      intro hu
      subst u
      exact hne (complete_iff.mpr (by simpa [budget,allows] using hb))
  split
  · rename_i he
    intro ht
    exact Pack.take (u := [c]) (by simp)
      (by simpa [budget,allows] using complete_iff.mp he) ht
  intro h
  obtain ⟨u,v,rfl,_,hb,ht⟩ := split_pack h
  exact Pack.take (u := c::u) (by simp) (join_budget (legal_step c x z) hb) ht

/-- The residual word is computed without inspecting future capacities. -/
def pending (x : ℝ) (w : List ℝ) : List Slot → List ℝ
  | [] => w
  | b::bs => match w with
    | [] => []
    | a::u => if advance b x a = a then pending a u bs
              else pending (advance b x a) (a::u) bs

theorem deadline : Pack x w cs ↔ pending x w cs = [] := by
  induction cs generalizing w x with
  | nil => exact ⟨unused,fun h => by rw [pending] at h; rw [h]; exact .done⟩
  | cons c cs ih =>
    cases w with
    | nil => exact ⟨fun _ => rfl, fun _ => .done⟩
    | cons z w =>
      rw [earliest,pending]
      split <;> exact ih

end Clock
end Memory
