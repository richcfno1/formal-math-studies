import Eliminate

noncomputable section
namespace WaveGain
open Finset

open scoped Classical
variable {S : Type} {E : Rules S} {H : ℝ}

/-- Nonempty directed walks, with multiplied gain and disjoined flags. -/
inductive Path (E : Rules S) : Arc S → Prop
  | one {e} : e ∈ E → Path E e
  | step {e f} : Path E e → Path E f → e.dst = f.src → Path E (join e f)

theorem path_ok {x : S → ℝ} {e : Arc S} (h : ∀ e ∈ E, satisfies x e)
    (w : Path E e) : satisfies x e := by
  induction w with
  | one he => exact h _ he
  | step _ _ hlink ih1 ih2 => exact compose ih1 ih2 hlink

theorem path_of_sweep (l : List S) {A : Rules S} (ha : ∀ e ∈ A, Path E e) :
    ∀ e ∈ sweep l A, Path E e := by
  induction l generalizing A with
  | nil => exact ha
  | cons v l ih =>
    apply ih
    intro e he
    rcases pivot_mem.mp he with hx|⟨a,a1,b,b1,h1,h2,rfl⟩
    · exact ha _ hx
    · exact Path.step (ha _ a1) (ha _ b1) (h1.trans h2.symm)

def Consistent (E : Rules S) := ∀ e, Path E e → e.src = e.dst → cmp e.flag e.gain 1

def Capped (E : Rules S) (H : ℝ) := ∀ e, Path E e → cmp e.flag e.gain H

variable [Fintype S]

def close (E : Rules S) := sweep univ.toList E

theorem decide_box (hH : 1 ≤ H) :
    Assign E H ↔ Loops (close E) ∧ Ceiling (close E) H :=
  elimination (fun _ => mem_toList.mpr (mem_univ _)) hH

theorem path_test (hH : 1 ≤ H) : Assign E H ↔ Consistent E ∧ Capped E H := by
  constructor
  · rintro ⟨x,hx,h⟩
    constructor
    · intro e he
      exact check_loops (E := {e}) (fun i => lt_of_lt_of_le zero_lt_one (hx i).1)
        (fun f hf => by rw [mem_singleton.mp hf]; exact path_ok h he) _ (mem_singleton_self _)
    · intro e he
      exact check_ceiling (E := {e}) hx
        (fun f hf => by rw [mem_singleton.mp hf]; exact path_ok h he) _ (mem_singleton_self _)
  · rintro ⟨hc,hb⟩
    have f : ∀ e ∈ close E, Path E e := path_of_sweep _ (fun _ he => Path.one he)
    exact (decide_box hH).mpr ⟨fun e he => hc e (f e he), fun e he => hb e (f e he)⟩

def levels (E : Rules S) : Finset ℝ := insert 1 ((close E).image Arc.gain)
def peak (E : Rules S) := (levels E).max' (insert_nonempty _ _)
def OpenTop (E : Rules S) := ∃ e ∈ close E, e.gain = peak E ∧ e.flag

theorem one_le_peak (E : Rules S) : 1 ≤ peak E := le_max' _ _ (mem_insert_self _ _)

theorem le_peak {e : Arc S} (he : e ∈ close E) : e.gain ≤ peak E :=
  le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨e,he,rfl⟩))

theorem sharp (hH : 1 ≤ H) :
    Assign E H ↔ Loops (close E) ∧ cmp (OpenTop E) (peak E) H := by
  rw [decide_box hH, and_congr_right_iff]
  intro _
  constructor
  · intro h
    constructor
    · apply max'_le
      intro x hx
      rcases mem_insert.mp hx with rfl|h1
      · exact hH
      obtain ⟨e,he,rfl⟩ := mem_image.mp h1
      exact (h _ he).1
    · rintro ⟨e,he,eq,hs⟩
      rw [← eq]
      exact (h _ he).2 hs
  · intro h e he
    refine ⟨(le_peak he).trans h.1, fun d => ?_⟩
    rcases (le_peak he).eq_or_lt with e1|e1
    · rw [e1]
      exact h.2 ⟨e,he,e1,d⟩
    · exact e1.trans_le h.1

theorem loop_criterion : Loops (close E) ↔ Consistent E := by
  constructor
  · intro hl
    have hh : 1 ≤ peak E + 1 := by linarith [one_le_peak E]
    have h : Assign E (peak E+1) := (sharp hh).mpr ⟨hl,cmp_open _ (by linarith)⟩
    exact ((path_test hh).mp h).1
  · intro h e he
    exact h e (path_of_sweep univ.toList (fun e he => Path.one he) e he)

end WaveGain
