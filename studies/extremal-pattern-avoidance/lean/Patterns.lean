import Greedy
namespace Patterns

theorem twice_tri (i : Nat) : 2*tri i=i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tri,Nat.mul_add,ih,Nat.succ_mul i (i+1+1),Nat.mul_succ i (i+1)]
    omega

theorem cap_formula (q : Nat) :
    cap true q=(q+2)*(q+3)/2+2 ∧ cap false q=q+3 := by
  have h := twice_tri (q+2)
  change 2*tri (q+2)=(q+2)*(q+3) at h
  rw [cap_strict,cap_loose]
  omega

/-- The parameter t represents q−1. Each of the infinitely many patterns has
avoidability index 3. The greedy run from its prescribed initial word stops
on every nonempty ordered alphabet. -/
theorem obstruction_family (s : Bool) (t n : Nat) (h : 0<n) :
    Index s (pat (t+1)) 3 ∧
    Extremal s (pat (t+1)) (terminal s (t+1) n) ∧
    (terminal s (t+1) n).length=n*cap s (t+1) ∧
    Steps s (pat (t+1)) [(⟨0,h⟩ : Fin n)] (n*cap s (t+1)-1) (terminal s (t+1) n) ∧
    ¬Infinite s (pat (t+1)) [(⟨0,h⟩ : Fin n)] :=
  ⟨exact_index _ _,extremal ..,terminal_length ..,from_first s t n h,
    (from_first s t n h).stops (extremal ..)⟩

theorem refute15 (s : Bool) : ¬Conjecture15 s := by
  intro f
  exact f (pat 1) (by simp [pat]) 3 (exact_index s 0) _ (extremal s 0 4)

theorem refute16 (s : Bool) : ¬Conjecture16 s := by
  intro f
  obtain ⟨g,k,d,_⟩ := f (pat 1) (by simp [pat]) 3 (exact_index s 0) 3 (by decide) (by decide)
  exact (from_first s 0 3 (by decide)).stops (extremal s 0 3) ⟨g,k,d⟩

/-- The journal imposes injectivity on images of variables. -/
theorem journal : ¬Conjecture15 true ∧ ¬Conjecture16 true :=
  ⟨refute15 true,refute16 true⟩

/-- The other convention permits distinct variables to receive equal words. -/
theorem unrestricted : ¬Conjecture15 false ∧ ¬Conjecture16 false :=
  ⟨refute15 false,refute16 false⟩
end Patterns
