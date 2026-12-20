import Base

namespace Peak
open scoped Classical
noncomputable section

theorem profile_cons_iff {d : ℕ} {t : List ℕ} :
    profile (d::t) ↔ 2 ≤ d ∧ ∀ e ∈ t, 2 ≤ e := by
  simp [profile]

theorem profile_sum_ge_two {D : List ℕ} (h : profile D) : 2 ≤ D.sum := by
  cases D with
  | nil => exact (h.1 rfl).elim
  | cons d t =>
    have hd := (profile_cons_iff.mp h).1
    rw [List.sum_cons]
    omega

theorem tail_profile {d e : ℕ} {t : List ℕ} (h : profile (d::e::t)) : profile (e::t) :=
  ⟨by simp,(profile_cons_iff.mp h).2⟩

theorem marks_length {D : List ℕ} (h : profile D) : (marks D).length = D.sum - 1 := by
  induction D with
  | nil => exact (h.1 rfl).elim
  | cons d t ih =>
    have hd := (profile_cons_iff.mp h).1
    cases t with
    | nil => simp [marks]
    | cons e t =>
      have hh := tail_profile h
      have he := profile_sum_ge_two hh
      rw [marks,List.length_append,List.length_replicate,List.length_cons,ih hh]
      simp only [List.sum_cons] at he ⊢
      omega

theorem marks_count {D : List ℕ} (h : profile D) :
    (marks D).count true + 1 = D.length := by
  induction D with
  | nil => exact (h.1 rfl).elim
  | cons d t ih =>
    cases t with
    | nil => simp [marks,List.count_replicate]
    | cons e t =>
      have hh := ih (tail_profile h)
      rw [marks,List.count_append,List.count_replicate,List.count_cons,List.length_cons]
      simpa using congrArg Nat.succ hh

theorem first_gap (d : ℕ) (t : List ℕ) :
    ((marks (d::t)).takeWhile Bool.not).length = d-1 := by
  cases t <;> simp [marks]

theorem marks_injective {D E : List ℕ} (h : profile D) (k : profile E)
    (eq : marks D = marks E) : D = E := by
  induction D generalizing E with
  | nil => exact (h.1 rfl).elim
  | cons d t ih =>
    cases E with
    | nil => exact (k.1 rfl).elim
    | cons e l =>
      have hd := (profile_cons_iff.mp h).1
      have he := (profile_cons_iff.mp k).1
      have fg : d-1 = e-1 := by rw [← first_gap d t, eq, first_gap]
      have de : d = e := by omega
      subst e
      have len : t.length = l.length := by
        have ha := marks_count h
        have hb := marks_count k
        rw [eq] at ha
        simp only [List.length_cons] at ha hb
        omega
      cases t with
      | nil => rw [show l = [] by simpa using len.symm]
      | cons a t =>
        cases l with
        | nil => simp at len
        | cons b l =>
          rw [marks,marks] at eq
          have tail := List.append_cancel_left eq
          exact congrArg (List.cons d) (ih (tail_profile h) (tail_profile k)
            (List.cons.inj tail).2)

theorem profile_exists {n s : ℕ} (h : 2*s+1 ≤ n) :
    ∃ D, profile D ∧ D.length = s+1 ∧ D.sum = n+1 := by
  refine ⟨(n+1-2*s)::List.replicate s 2,?_,by simp,?_⟩
  · rw [profile_cons_iff]
    exact ⟨by omega,fun e he => by
      have := (List.mem_replicate.mp he).2
      omega⟩
  · rw [List.sum_cons,List.sum_replicate,smul_eq_mul]
    omega

end
end Peak
