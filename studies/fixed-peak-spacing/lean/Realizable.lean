import Profiles

namespace Peak
open scoped Classical
noncomputable section

/-- No consecutive peaks and no peak at the right endpoint. -/
def admissible : List Bool → Prop
  | [] => True
  | [b] => b = false
  | a::b::t => (a = true → b = false) ∧ admissible (b::t)

theorem admissible_tail {a : Bool} {l : List Bool} (h : admissible (a::l)) :
    admissible l := by
  cases l with
  | nil => trivial
  | cons => exact h.2

theorem peaks_admissible (x y : ℕ) (l : List ℕ) (hy : ∀ a ∈ l, a ≤ y) :
    admissible (peaks x l y) := by
  induction l generalizing x with
  | nil => trivial
  | cons a l ih =>
    have ha := hy a (by simp)
    cases l with
    | nil => simp [peaks,admissible,not_lt.mpr ha]
    | cons b t =>
      have tail_ok := ih a (fun z hz => hy z (by simp [hz]))
      cases t with
      | nil =>
        rw [peaks,peaks,admissible]
        refine ⟨?_,tail_ok⟩
        intro e
        have d := (of_decide_eq_true e).2
        exact decide_eq_false (fun w => (lt_asymm d w.1).elim)
      | cons c t =>
        rw [peaks,peaks,admissible]
        refine ⟨?_,tail_ok⟩
        intro e
        have d := (of_decide_eq_true e).2
        exact decide_eq_false (fun w => (lt_asymm d w.1).elim)

theorem starts_false (n : ℕ) (l : List ℕ) (hl : l ≠ []) (hu : ∀ a ∈ l, a ≤ n) :
    ∃ r, peaks n l n = false :: r ∧ admissible r := by
  have g := peaks_admissible n n l hu
  cases l with
  | nil => contradiction
  | cons a t =>
    have ha := not_lt.mpr (hu a (by simp))
    cases t with
    | nil => exact ⟨[],by simp [peaks,ha],by trivial⟩
    | cons b t =>
      rw [peaks] at g ⊢
      exact ⟨_,by simp [ha],admissible_tail g⟩

theorem bump_mark (d : ℕ) (hd : 2 ≤ d) (l : List ℕ) :
    marks ((d+1)::l) = false :: marks (d::l) := by
  have step : d+1-1 = (d-1)+1 := by omega
  cases l with
  | nil => rw [marks,marks,step,List.replicate_succ]
  | cons => rw [marks,marks,step,List.replicate_succ,List.cons_append]

theorem build_profile (r : List Bool) (hr : admissible r) :
    ∃ D, profile D ∧ marks D = false::r := by
  match r with
  | [] => exact ⟨[2],by simp [profile],rfl⟩
  | false::t =>
    obtain ⟨D,hD,hm⟩ := build_profile t (admissible_tail hr)
    cases D with
    | nil => exact (hD.1 rfl).elim
    | cons d l =>
      obtain ⟨hd,hl⟩ := profile_cons_iff.mp hD
      exact ⟨(d+1)::l,profile_cons_iff.mpr ⟨by omega,hl⟩,by rw [bump_mark _ hd,hm]⟩
  | [true] => simp [admissible] at hr
  | true::b::t =>
    have eb : b = false := hr.1 rfl
    subst b
    obtain ⟨D,hD,hm⟩ := build_profile t (admissible_tail hr.2)
    cases D with
    | nil => exact (hD.1 rfl).elim
    | cons d l =>
      exact ⟨2::d::l,profile_cons_iff.mpr ⟨le_rfl,hD.2⟩,by rw [marks,hm]; rfl⟩
termination_by r.length

theorem count_profile {n : ℕ} (hn : 0 < n) {p : List Bool} (hp : p.length = n)
    (hc : 0 < count n p) :
    ∃ D, profile D ∧ marks D = p ∧ D.sum = n+1 ∧ D.length = p.count true + 1 := by
  obtain ⟨π,hπ⟩ := Finset.card_pos.mp hc
  have pat : patternOf π = p := (Finset.mem_filter.mp hπ).2
  let l := List.ofFn fun i => (π i).val
  have hu : ∀ a ∈ l, a ≤ n := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (π i).isLt.le
  have hl : l ≠ [] := by simpa [l] using Nat.ne_of_gt hn
  obtain ⟨r,e,hr⟩ := starts_false n l hl hu
  obtain ⟨D,hD,h⟩ := build_profile r hr
  have he : marks D = p := h.trans (e.symm.trans pat)
  refine ⟨D,hD,he,?_,?_⟩
  · have len := marks_length hD
    rw [he,hp] at len
    omega
  · rw [← he,marks_count hD]

end
end Peak
