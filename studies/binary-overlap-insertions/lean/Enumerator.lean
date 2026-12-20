import Boundary

namespace Overlap

def children (w : Word) : List Word :=
  ([false :: w,true :: w]).filter headOK

def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => (words n).flatMap children

theorem words_complete {w : Word} (hw : Free w) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    rw [List.length_cons,words]
    obtain ⟨ha,h⟩ := cons_free.mp hw
    exact List.mem_flatMap.mpr ⟨w,ih h,List.mem_filter.mpr ⟨by cases a <;> simp,ha⟩⟩

theorem appears {w : Word} {n : ℕ} (hw : Free w) (h : w.length = n) : w ∈ words n :=
  h ▸ words_complete hw

theorem words_sound {n : ℕ} {w : Word} (hw : w ∈ words n) : Free w ∧ w.length = n := by
  induction n generalizing w with
  | zero =>
    have e : w = [] := by simpa [words] using hw
    exact e.symm ▸ And.intro free_nil rfl
  | succ n ih =>
    rw [words,List.mem_flatMap] at hw
    obtain ⟨v,hv,h⟩ := hw
    obtain ⟨vf,vl⟩ := ih hv
    simp only [children,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h.1 with rfl|rfl <;> exact ⟨cons_free.mpr ⟨h.2,vf⟩,by simp [vl]⟩

/-- A cheap rejection test inspecting a given number of starting positions. -/
def starts : ℕ → Word → Bool
  | 0, _ => true
  | k+1, w => headOK w && starts k w.tail

theorem starts_of_free {w : Word} (hw : Free w) (k : ℕ) : starts k w = true := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [starts,Bool.and_eq_true]
    cases w with
    | nil => exact ⟨rfl,ih free_nil⟩
    | cons a w => exact ⟨(cons_free.mp hw).1,ih (cons_free.mp hw).2⟩

def code : Word → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2*code w

end Overlap
