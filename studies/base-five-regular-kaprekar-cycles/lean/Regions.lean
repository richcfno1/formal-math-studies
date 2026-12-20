import States

noncomputable section
namespace Kaprekar
open Finset


open List
theorem output (s m x y z w : ℕ) :
    packed s m (out x y z w) = ⟨s,m*x+m*z,2*(m*y),m*x+m*z,m*w+s⟩ := by
  simp [packed,out,Nat.mul_add,mul_left_comm]

variable {s m a b c : ℕ}

theorem region1 (hs : 0 < s) (hm : 0 < m) (_ga : 0 < a) (_gb : 0 < b) (_gc : 0 < c)
    (t : c < a ∧ c < b) :
    idx (packed s m ⟨a,b,c⟩).size (packed s m ⟨a,b,c⟩).delta =
    packed s m (out (c) (a-c) (c) (b-c)) := by
  rw [output]
  have ht : 0 < (c) := by omega
  apply ribbon (m:=2) (p:=1) (q:=1) (r:=2) (d:=4) (e:=3) (f:=3)
    hs (Nat.mul_pos hm ht) rfl rfl rfl
  simp only [strip,packed,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals simp only [← Nat.mul_add, Nat.mul_right_inj (by omega : m ≠ 0)]
  all_goals omega

theorem region2 (hs : 0 < s) (hm : 0 < m) (_ga : 0 < a) (_gb : 0 < b) (_gc : 0 < c)
    (t : b < c ∧ c < a) :
    idx (packed s m ⟨a,b,c⟩).size (packed s m ⟨a,b,c⟩).delta =
    packed s m (out (c) (a-c) (b) (c-b)) := by
  rw [output]
  have ht : 0 < (b) := by omega
  apply ribbon (m:=3) (p:=1) (q:=1) (r:=2) (d:=4) (e:=3) (f:=3)
    hs (Nat.mul_pos hm ht) rfl rfl rfl
  simp only [strip,packed,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals simp only [← Nat.mul_add, Nat.mul_right_inj (by omega : m ≠ 0)]
  all_goals omega

theorem region3 (hs : 0 < s) (hm : 0 < m) (_ga : 0 < a) (_gb : 0 < b) (_gc : 0 < c)
    (t : a < c ∧ c < b) :
    idx (packed s m ⟨a,b,c⟩).size (packed s m ⟨a,b,c⟩).delta =
    packed s m (out (a) (c-a) (a) (b-c)) := by
  rw [output]
  have ht : 0 < (a) := by omega
  apply ribbon (m:=2) (p:=1) (q:=2) (r:=2) (d:=4) (e:=4) (f:=3)
    hs (Nat.mul_pos hm ht) rfl rfl rfl
  simp only [strip,packed,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals simp only [← Nat.mul_add, Nat.mul_right_inj (by omega : m ≠ 0), Nat.add_right_cancel_iff]
  all_goals omega

theorem region4 (hs : 0 < s) (hm : 0 < m) (_ga : 0 < a) (_gb : 0 < b) (_gc : 0 < c)
    (t : a < c ∧ b < c ∧ c < a+b) :
    idx (packed s m ⟨a,b,c⟩).size (packed s m ⟨a,b,c⟩).delta =
    packed s m (out (a) (c-a) (a+b-c) (c-b)) := by
  rw [output]
  have ht : 0 < (a+b-c) := by omega
  apply ribbon (m:=3) (p:=1) (q:=2) (r:=2) (d:=4) (e:=4) (f:=3)
    hs (Nat.mul_pos hm ht) rfl rfl rfl
  simp only [strip,packed,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals simp only [← Nat.mul_add, Nat.mul_right_inj (by omega : m ≠ 0), Nat.add_right_cancel_iff]
  all_goals omega

theorem region5 (hs : 0 < s) (hm : 0 < m) (_ga : 0 < a) (_gb : 0 < b) (_gc : 0 < c)
    (t : a+b < c ∧ c < 2*a+b) :
    idx (packed s m ⟨a,b,c⟩).size (packed s m ⟨a,b,c⟩).delta =
    packed s m (out (a) (b) (c-a-b) (2*a+b-c)) := by
  rw [output]
  have ht : 0 < (c-a-b) := by omega
  apply ribbon (m:=3) (p:=1) (q:=2) (r:=3) (d:=4) (e:=4) (f:=4)
    hs (Nat.mul_pos hm ht) rfl rfl rfl
  simp only [strip,packed,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals simp only [← Nat.mul_add, Nat.mul_right_inj (by omega : m ≠ 0), Nat.add_right_cancel_iff]
  all_goals omega

theorem region6 (hs : 0 < s) (hm : 0 < m) (_ga : 0 < a) (_gb : 0 < b) (_gc : 0 < c)
    (t : 2*a+b < c) :
    idx (packed s m ⟨a,b,c⟩).size (packed s m ⟨a,b,c⟩).delta =
    packed s m (out (a) (b) (a) (c-2*a-b)) := by
  rw [output]
  have ht : 0 < (a) := by omega
  apply ribbon (m:=4) (p:=1) (q:=2) (r:=3) (d:=4) (e:=4) (f:=4)
    hs (Nat.mul_pos hm ht) rfl rfl rfl
  simp only [strip,packed,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  simp only [← Nat.mul_add, Nat.mul_right_inj (by omega : m ≠ 0), Nat.add_right_cancel_iff]
  omega

theorem transition (hs : 0 < s) (hm : 0 < m) {u : Triple} (h : Good u) :
    idx (packed s m u).size (packed s m u).delta = packed s m (move u) := by
  obtain ⟨a,b,c⟩ := u
  have t := h.branch
  simp only [Good] at h
  have ga : 0<a := by omega
  have gb : 0<b := by omega
  have gc : 0<c := by omega
  generalize move _ = v at *
  rcases t with ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,e2,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,rfl⟩
  · exact region1 hs hm ga gb gc (by omega)
  · exact region2 hs hm ga gb gc (by omega)
  · exact region3 hs hm ga gb gc (by omega)
  · exact region4 hs hm ga gb gc (by omega)
  · exact region5 hs hm ga gb gc (by omega)
  · exact region6 hs hm ga gb gc (by omega)

end Kaprekar
