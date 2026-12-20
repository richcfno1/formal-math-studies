import Completion
import Cut
namespace Minimum
open List
variable {u : Word} {b m d x : ℕ}

theorem before_count {b d : ℕ} (hd : d≤b) (m x : ℕ) : (before b m d).count x ≤ b := by
  rw [before,count_append,fill_count,rep_count]
  by_cases e : x=1
  · simp [e,tick,band]
  by_cases f : x=3
  · simp [f,tick,band]
    split_ifs <;> omega
  by_cases g : x=m+3
  · simp [g,tick,band]
    split_ifs <;> omega
  simp [tick,band,Ne.symm e,Ne.symm f,Ne.symm g]
  split <;> omega

theorem before_start (hb : 3≤b) (m d : ℕ) : ∃ w, before b m d=1::w := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  rw [Nat.add_comm] at e
  rw [e,before,fill,replicate_succ]
  simp

theorem ramp_low {a x : ℕ} (h : x<a) (m d : ℕ) : (ramp m d a).count x=0 := by
  have u := ramp_count m d a x
  simp [tick,band,show a+m≠x by omega,show a≠x by omega,show ¬a<x by omega] at u
  exact u

theorem ramp_clear {d b : ℕ} (hb : 3≤b) (hd : d≤b) (m a : ℕ) :
    Clear (b+1) (ramp m d a) := by
  induction m generalizing a with
  | zero => apply small_clear;simp [ramp]
  | succ m ih =>
    rw [ramp]
    apply merge_clear _ _ (ih _)
    · rw [count_append,count_append,ramp_low (by omega)]
      simp [count_replicate]
      omega
    · apply small_clear
      intro x
      rw [count_replicate]
      split <;> omega

theorem suffix_low (g : u <:+ stack b m d) (a : 2∉u) : u.count 1=0 := by
  cases d with
  | zero =>
    have t := g.sublist.count_le 1
    simpa [stack] using t
  | succ d =>
    rw [split] at g
    have t := (right_cut g a).sublist.count_le 1
    rw [ramp_low (by decide)] at t
    omega

theorem without_two (hb : 3≤b) (hd : d≤b+1) (h : u <:+: stack b m d)
    (du : Divisible (b+1) u) (a : 2∉u) : u=[] := by
  induction d with
  | zero =>
    have q := h.sublist.length_le
    simpa [stack] using q
  | succ d ih =>
    rw [split] at h
    rcases middle_cut h a with g|g
    · rcases infix_append_iff.mp g with f|f|⟨l,r,e,ls,rp⟩
      · exact ih (by omega) f
      · exact small_clear (k:=b+1) (fun x => Nat.lt_succ_of_le (before_count (by omega) m x))
          u f du
      · have z := suffix_low ls (by intro hx;apply a;rw [e];simp [hx])
        have v := (rp.sublist.count_le 1).trans (before_count (by omega) m 1)
        have au : 1∉u := du.absent (by rw [e,count_append,z];omega)
        obtain ⟨w,t⟩ := before_start hb m d
        rw [t] at rp
        have x : r=[] := prefix_nil rp (by intro hx;apply au;rw [e];simp [hx])
        apply ih (by omega)
        rw [e,x,append_nil]
        exact ls.isInfix
    · exact ramp_clear hb (by omega) m 3 u g du

end Minimum
