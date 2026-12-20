import Mathlib.Data.List.Induction
import Check

namespace Backward

variable {x y z e : Bool} {n t r : Nat}

theorem every_true {p : Nat → Bool} (h : every p n = true) (hr : r < n) :
    p r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases a : r=n
    · exact a.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem certificates (x y z : Bool) : ∃ t n, certificate x y z t n = true := by
  cases x <;> cases y <;> cases z
  · exact ⟨_,_,checked000⟩
  · exact ⟨_,_,checked001⟩
  · exact ⟨_,_,checked010⟩
  · exact ⟨_,_,checked011⟩
  · exact ⟨_,_,checked100⟩
  · exact ⟨_,_,checked101⟩
  · exact ⟨_,_,checked110⟩
  · exact ⟨_,_,checked111⟩

theorem follows (h : certificate x y z t n = true) (hr : r < n) (e : Bool) :
    checkEdge x y z e t n r = true := by
  have := every_true (Bool.and_eq_true_iff.mp h).2 hr
  exact (match e with
    | false => (Bool.and_eq_true_iff.mp this).1
    | true => (Bool.and_eq_true_iff.mp this).2)

def tracks (t r : Nat) (x y z : Bool) (v : List Bool) : Prop :=
  entry t r 0 = scan 0 ([x,y,z] ++ v) ∧
  entry t r 1 = scan 0 ([false,x,y,z] ++ v) ∧
  entry t r 2 = scan 0 v

theorem reach (h : certificate x y z t n = true) (v : List Bool) :
    ∃ r, r<n ∧ tracks t r x y z v := by
  induction v using List.reverseRecOn with
  | nil =>
    simp only [certificate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact ⟨0,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2⟩
  | append_singleton v e ih =>
    obtain ⟨r,hr,a,b,c⟩ := ih
    have u := follows h hr e
    simp only [checkEdge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u
    refine ⟨_,u.1.1.1.1,?_⟩
    unfold tracks
    rw [← List.append_assoc,← List.append_assoc,read_append _ _ [e],
      read_append _ _ [e],read_append _ _ [e]]
    rw [u.1.1.1.2,u.1.1.2,u.1.2,a,b,c]
    exact ⟨rfl,rfl,rfl⟩

theorem universal (x y z e : Bool) (v : List Bool) :
    localTest x y z e (scan 0 ([x,y,z] ++ v)) (scan 0 ([false,x,y,z] ++ v))
      (scan 0 v) = true := by
  obtain ⟨t,n,h⟩ := certificates x y z
  obtain ⟨r,hr,a,b,c⟩ := reach h v
  rw [← a,← b,← c]
  exact (Bool.and_eq_true_iff.mp (follows h hr e)).2

theorem local_rule (x y z e : Bool) (v : List Bool)
    (h : output ([x,y,z] ++ v ++ [e]) < 3) :
    (z = true → output (v ++ [e,false,x,y]) < 3) ∧
    (e = true → output ([false,x,y,z] ++ v) < 3) ∧
    output ([x,y,z] ++ v ++ [e]) =
      mex (if z then output (v ++ [e,false,x,y]) else 3)
          (if e then output ([false,x,y,z] ++ v) else 3) := by
  unfold output at h ⊢
  rw [read_append _ _ [e]] at h ⊢
  rw [read_append _ _ [e,false,x,y]]
  have u := universal x y z e v
  unfold localTest at u
  have ht : ¬ label (edge (scan 0 ([x,y,z] ++ v)) e) = 3 := Nat.ne_of_lt h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',decide_eq_true_eq,
    beq_iff_eq,ht,false_or] at u
  refine ⟨?_,?_,u.2⟩
  · intro hz
    simpa only [hz,Bool.true_eq_false,false_or,ite_true,scan] using u.1.1
  · intro he
    simpa only [he,Bool.true_eq_false,false_or,ite_true,scan] using u.1.2

end Backward
