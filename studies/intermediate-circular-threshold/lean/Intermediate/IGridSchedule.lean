import Intermediate.IGridScheduleRoom

/-!
# Scheduling the four-cycle advances

The tile size is the least power of four at least 128A. Guards detect any
short positive shift, data groups recover tokens, and the net exponent in
each tile is zero except for the designated correction in type II.
-/
namespace IGrid
namespace Scheduling
variable {m A g : Nat}

def output (m g : Nat) (specialII : Nat → Bool) (w : Nat → Fin (4*A+2))
    (k j : Nat) : Bool :=
  match role m g j with
  | .always => true
  | .guard a => pause a k
  | .correction => correction (4^g) specialII k
  | .data r => data w r k

variable (specialII : Nat → Bool) (w : Nat → Fin (4*A+2))

theorem output_guard {j a : Nat} (e : role m g j = .guard a) (k : Nat) :
    output m g specialII w k j = pause a k := by rw [output,e]

theorem output_even (m g k j : Nat) (he : j%2=0) :
    output m g specialII w k j = true := by simp [output,role,he]

theorem output_top (m g k j : Nat) (he : m ≤ j+1) :
    output m g specialII w k j = true := by simp [output,role,he]

theorem output_data {j r : Nat} (e : role m g j = .data r) (k : Nat) :
    output m g specialII w k j = data w r k := by rw [output,e]

theorem output_correction {j : Nat} (e : role m g j = .correction) (k : Nat) :
    output m g specialII w k j = correction (4^g) specialII k := by rw [output,e]

theorem guards (h : Room m A g) : Guards m A (output m g specialII w) := by
  constructor
  · exact fun k j _ he => output_even specialII w m g k j he
  · exact fun k j e => output_guard specialII w (first_role h j e) k
  intro d hd hi
  have lo := h.lower
  obtain ⟨a,r,ha,hr,rfl⟩ := valuation (g:=g) hd (by omega)
  by_cases zero : a=0
  · subst a
    refine ⟨0,by have := h.wide; omega,?_⟩
    intro k
    rw [all_weight (fun i => output_even specialII w m g i 0 rfl)]
    simpa using hr
  obtain ⟨j,hj,e⟩ := guard_level h a (by omega) ha
  exact ⟨j,hj,guard_miss (output_guard specialII w e) (by omega) r hr⟩

theorem make (h : Room m A g) : Schedule m A (4^g) specialII w (output m g specialII w) := by
  have levels := h.levels
  have md : 16 ∣ 4^g := Nat.pow_dvd_pow 4 (by omega : 2 ≤ g)
  have eight := Nat.dvd_trans (by decide : 8 ∣ 16) md
  have four := multiple (a:=g) (by omega)
  have size : 16 ≤ 4^g := Nat.pow_le_pow_right (n:=4) (i:=2) (by decide) (by omega)
  refine ⟨guards specialII w h,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun k => output_top specialII w m g k (m-1) (by omega)
  · intro k l j hj
    rw [output_top specialII w m g k j (by omega),output_top specialII w m g l j (by omega)]
  · intro k
    exact output_guard specialII w (second_role h) k
  · apply data_recover h.bits
    intro r hr
    obtain ⟨j,e⟩ := token_role h r hr
    exact ⟨j,output_data specialII w e⟩
  · intro k hk j
    cases e : role m g j with
    | always => rw [output,e]
    | guard a =>
      have ⟨ha,lt⟩ := guard_bounds h e
      rw [output_guard specialII w e,guard_last ha (Nat.pow_dvd_pow _ (by omega : a ≤ g)) _ hk]
    | correction =>
      rw [output_correction specialII w e,correction_last _ (by omega) _ hk]
    | data r => rw [output_data specialII w e,data_last _ _ eight _ hk]
  · intro i j
    by_cases hj : j=5
    · have e := (correction_iff h j).mpr hj
      rw [correction_net (output_correction specialII w e) (by omega) four]
      simp [hj]
    rw [ite_eq_right (by omega : ¬ (j=5 ∧ specialII i=true))]
    cases e : role m g j with
    | always =>
      rw [all_weight (j:=j) (mask:=output m g specialII w) (by intro k;rw [output,e]),four]
    | guard a => exact guard_net (output_guard specialII w e) (guard_bounds h e).2 _
    | correction => exact False.elim (hj ((correction_iff h j).mp e))
    | data r => exact data_net (output_data specialII w e) eight _
  · intro J T ht hp hw k
    funext j
    cases e : role m g j with
    | always => rw [output,output,e]
    | guard a =>
      rw [output_guard specialII w e,output_guard specialII w e,
        guard_periodic (Nat.pow_dvd_pow 4 (Nat.le_of_lt (guard_bounds h e).2))]
    | correction =>
      rw [output_correction specialII w e,output_correction specialII w e,
        correction_periodic (by omega) hp]
    | data r => rw [output_data specialII w e,output_data specialII w e,ht,data_periodic hw]

end Scheduling

theorem schedule {m A h : Nat} (ha : 240 ≤ A) (sh : Grid.Shape m A h) :
    ∃ Q : Nat, 128*A ≤ Q ∧ 16 ∣ Q ∧
      ∀ (specialII : Nat → Bool) (w : Nat → Fin (4*A+2)),
        ∃ mask : Nat → Nat → Bool, Schedule m A Q specialII w mask := by
  obtain ⟨g,room,_⟩ := Scheduling.room ha sh
  have levels := room.levels
  refine ⟨4^g,room.lower,Nat.pow_dvd_pow 4 (by omega : 2 ≤ g),?_⟩
  exact fun specialII w => ⟨_,Scheduling.make specialII w room⟩

end IGrid
