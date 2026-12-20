import Factors

noncomputable section
namespace SQ

def mirror (l : ℕ) (u : Word) : Word := fun j => u (l-1-j)
def rev (l : ℕ) (P : Test) : Test := fun u => P (mirror l u)
def width (x : Bool) (l d : ℕ) := pos x (d+(l-1)) - pos x d + 1
def phase (x : Bool) (l d : ℕ) := ((if x then 2 else 1)+6-(l-1)%3-d%3)%3

variable {P : Test} {l : ℕ}

theorem Local.rev_local (h : Local P l) : Local (rev l P) l := by
  refine ⟨fun _ => h.unit _,?_⟩
  intro u v e
  apply h.localize
  intro j hj
  exact e _ (by omega : l-1-j < l)

theorem Local.width_local (h : Local P l) (x : Bool) (d : ℕ) :
    Local (pull x d P) (width x l d) := by
  apply h.reduce
  intro j hj
  cases x <;> simp [width,pos] <;> omega

theorem reflect_sum (x : Bool) (a b : ℕ) (h : (a+b)%3 = if x then 2 else 1) :
    pos x a + pos x b = pos x (a+b) := by
  have helper (m n : ℕ) (e : (m+n)%3=2) : m/3+n/3=(m+n)/3 := by omega
  cases x
  · change (a+b)%3=1 at h
    simp only [pos,Bool.false_eq_true,ite_false,mul_add]
    apply helper
    omega
  · exact helper _ _ h

theorem reflection (h : Local P l) (x : Bool) (d : ℕ) :
    pull x (phase x l d) (rev l P) = rev (width x l d) (pull x d P) := by
  funext u
  apply h.localize
  intro j hj
  have hf : (phase x l d + (l-1-j))%3 = (if x then 1 else 2) ↔
      (d+j)%3 = (if x then 1 else 2) := by
    cases x <;> simp [phase] <;> omega
  have he : pos x (phase x l d + (l-1-j)) - pos x (phase x l d) =
      width x l d - 1 - (pos x (d+j) - pos x d) := by
    have e : (phase x l d + (d+(l-1)))%3 = if x then 2 else 1 := by
      cases x <;> simp [phase] <;> omega
    have e' : phase x l d + (l-1-j) + (d+j) = phase x l d + (d+(l-1)) := by omega
    have u := reflect_sum x _ _ e
    have v := reflect_sum x (phase x l d + (l-1-j)) (d+j) (by rw [e']; exact e)
    rw [e'] at v
    have hv : pos x d ≤ pos x (d+(l-1)) := by cases x <;> simp [pos] <;> omega
    have hu : pos x d ≤ pos x (d+j) := by cases x <;> simp [pos] <;> omega
    unfold width
    omega
  simp only [mirror,block,hf,he]

theorem perm_phase (x : Bool) (l : ℕ) (f : ℕ → ℝ) :
    f 0+f 1+f 2 = f (phase x l 0)+f (phase x l 1)+f (phase x l 2) := by
  have hs :
      phase x l 0 = 0 ∧ phase x l 1 = 2 ∧ phase x l 2 = 1 ∨
      phase x l 0 = 1 ∧ phase x l 1 = 0 ∧ phase x l 2 = 2 ∨
      phase x l 0 = 2 ∧ phase x l 1 = 1 ∧ phase x l 2 = 0 := by
    cases x <;> simp [phase] <;> omega
  rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> ring

def delta (w : Word) (l : ℕ) (P : Test) := μ w P - μ w (rev l P)
def term (x : Bool) (l : ℕ) (P : Test) (d : ℕ) :=
  delta t (width x l d) (pull x d P)

theorem reflect_eq (h : Local P l) (x : Bool) :
    3 * delta (seq x) l P = term x l P 0 + term x l P 1 + term x l P 2 := by
  unfold term delta
  rw [mul_sub,recurrence h,recurrence h.rev_local,
    perm_phase x l (fun j => μ t (pull x j (rev l P)))]
  simp only [reflection h]
  ring

theorem short_rev (h : Local P l) (hl : l ≤ 2) : delta t l P = 0 := by
  by_cases he : l ≤ 1
  · have e : rev l P = P := by
      funext u
      apply h.localize
      intro j hj
      rw [mirror,show l-1-j=j by omega]
    rw [delta,e,sub_self]
  have e : l=2 := by omega
  subst l
  have hr (a b : Bool) : rev 2 P (seed a b) = P (seed b a) := by
    apply h.localize
    intro j hj
    have hj' : j=0 ∨ j=1 := by omega
    rcases hj' with rfl|rfl <;> rfl
  rw [delta,mean_t2 h,mean_t2 h.rev_local,hr,hr,hr,hr]
  ring

theorem triple_eq (h : Local P 3) :
    3 * delta t 3 P = delta t 3 (pull false 1 P) := by
  have e := reflect_eq h false
  unfold term at e
  rw [short_rev (h.width_local false 0) (by decide),
    short_rev (h.width_local false 2) (by decide),zero_add,add_zero] at e
  exact e

theorem reverse_t (h : Local P l) : delta t l P = 0 := by
  induction l using Nat.strong_induction_on generalizing P with
  | ind l ih =>
    by_cases ha : l ≤ 2
    · exact short_rev h ha
    by_cases hb : l=3
    · subst l
      have e := triple_eq (h.pull_local false 1)
      rw [pull_inv h le_rfl] at e
      linarith [triple_eq h]
    have hh (d : ℕ) : term false l P d = 0 :=
      ih _ (by simp [width,pos];omega : width false l d < l) (h.width_local false d)
    have e := reflect_eq h false
    rw [hh,hh,hh] at e
    change 3 * delta t l P = _ at e
    linarith

theorem reverse_x (h : Local P l) : delta X l P = 0 := by
  have hh (d : ℕ) : term true l P d = 0 := reverse_t (h.width_local true d)
  have e := reflect_eq h true
  rw [hh,hh,hh] at e
  change 3 * delta X l P = _ at e
  linarith

end SQ
