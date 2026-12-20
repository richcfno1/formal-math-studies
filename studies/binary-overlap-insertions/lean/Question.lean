import Termination

namespace Overlap

/-- Finite test of the priority rule for appending at the last gap. -/
def appendOK (w v : Word) : Bool :=
  check v && [false,true].any fun a =>
    (v == ins w w.length a) && (!a || !check (ins w w.length false))

theorem append_sound {w v : Word} (h : appendOK w v = true) : Greedy w v := by
  rw [appendOK,Bool.and_eq_true,List.any_eq_true] at h
  obtain ⟨hv,a,_,ha⟩ := h
  rw [Bool.and_eq_true,beq_iff_eq] at ha
  refine ⟨(check_spec v).mp hv,w.length,a,le_rfl,ha.1,?_⟩
  intro q b hq hb
  refine ⟨hq,?_⟩
  rintro rfl
  cases a <;> cases b <;> try decide
  have bad := ha.2
  rw [(check_spec _).mpr hb] at bad
  contradiction

def terminal : Word := [false,false,true,false,false,true,true,false,false,true,false,false]

def standard (i : ℕ) : Word := terminal.take (i+1)

set_option maxHeartbeats 10000000 in
theorem standard_test : (List.range 11).all
    (fun i => appendOK (standard i) (standard (i+1))) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem stop_test : (List.range (terminal.length+1)).all
    (fun i => [false,true].all (fun a => !check (ins terminal i a))) = true := by
  decide +kernel

theorem standard_run : Run Greedy standard 11 := by
  refine ⟨(check_spec _).mp (by decide),fun i hi => ?_⟩
  exact append_sound (List.all_eq_true.mp standard_test i (List.mem_range.mpr hi))

theorem terminal_stopped : Stopped terminal := by
  intro i hi a h
  have g := List.all_eq_true.mp stop_test i (List.mem_range.mpr (by omega))
  have k := List.all_eq_true.mp g a (by cases a <;> simp)
  rw [(check_spec _).mpr h] at k
  contradiction

theorem exact_standard :
    standard 0 = [false] ∧ Run Greedy standard 11 ∧ standard 11 = terminal ∧
      terminal.length = 12 ∧ Stopped terminal :=
  ⟨rfl,standard_run,rfl,rfl,terminal_stopped⟩

theorem question14_negative : ¬ Infinite [false] := no_infinite ((check_spec _).mp (by decide))

end Overlap
