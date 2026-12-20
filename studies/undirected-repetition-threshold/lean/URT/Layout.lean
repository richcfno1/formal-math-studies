import URT.Clock

namespace URT

structure Layout (n : Nat) where
  d : Nat
  hn : 6 ≤ n
  hd : d ≤ 2
  clock : Clock n

namespace Layout
variable {n : Nat} (g : Layout n)

def A := 3*n+g.d

def extra (u : Nat) : Prop := (1 ≤ g.d ∧ u = 1) ∨ (g.d = 2 ∧ u = 4)

instance (u : Nat) : Decidable (g.extra u) := by unfold extra; infer_instance

def late (t : Nat) := g.extra (t%n)
instance (t : Nat) : Decidable (g.late t) := by unfold late; infer_instance

def count (u : Nat) :=
  (if 1 ≤ g.d ∧ 1 < u then 1 else 0) + (if g.d = 2 ∧ 4 < u then 1 else 0)

def start (t : Nat) := 3*t+g.d*(t/n)+g.count (t%n)

theorem pos : 18 ≤ g.A := by unfold A; have := g.hn; omega

theorem endCount : g.count n = g.d := by
  have := g.hn
  have := g.hd
  unfold count
  split <;> split <;> omega

theorem more (u : Nat) : g.count (u+1) = g.count u + if g.extra u then 1 else 0 := by
  unfold count
  split <;> split <;> split <;> split <;> split <;> unfold extra at * <;> omega

include g in
theorem next_res (t : Nat) :
    ((t+1)%n = t%n+1 ∧ (t+1)/n = t/n ∧ t%n+1 < n) ∨
    ((t+1)%n = 0 ∧ (t+1)/n = t/n+1 ∧ t%n+1 = n) := by
  have h : 0 < n := by have := g.hn; omega
  have le := Nat.mod_lt t h
  by_cases e : t%n+1 < n
  · have f : t+1 = (t%n+1)+n*(t/n) := by have := Nat.mod_add_div t n; omega
    left
    rw [f,Nat.add_mul_div_left _ _ h,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]
    exact ⟨rfl,by omega,e⟩
  · have f : t+1 = n*(t/n+1) := by
      rw [Nat.mul_succ]; have := Nat.mod_add_div t n; omega
    right
    rw [f,Nat.mul_div_cancel_left _ h,Nat.mul_mod_right]
    exact ⟨rfl,rfl,by omega⟩

theorem step (t : Nat) : g.start (t+1) = g.start t+3+(if g.late t then 1 else 0) := by
  rw [start,start]
  unfold late
  have c := g.more (t%n)
  rcases g.next_res t with ⟨x,y,_⟩|⟨x,y,e⟩
  · rw [x,y]; omega
  · rw [x,y,Nat.mul_succ g.d]
    rw [e, g.endCount] at c
    have hz : g.count 0 = 0 := by simp [count]
    omega

theorem bounds (t : Nat) : g.start t + 3 ≤ g.start (t+1) ∧ g.start (t+1) ≤ g.start t + 4 := by
  rw [step]; split <;> omega

theorem cycle (t q : Nat) : g.start (t+n*q) = g.start t + g.A*q := by
  have h : 0 < n := by have := g.hn; omega
  rw [start,start,A,Nat.add_mul_div_left _ _ h,Nat.add_mul_mod_self_left,
    Nat.add_mul, Nat.mul_add, Nat.mul_add g.d, ← Nat.mul_assoc 3 n q]
  omega

theorem gap (t s : Nat) :
    g.start t+3*s ≤ g.start (t+s) ∧ g.start (t+s) ≤ g.start t+4*s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := g.bounds (t+s)
    rw [← Nat.add_assoc]
    omega

theorem mono {t s : Nat} (h : t ≤ s) : g.start t ≤ g.start s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have := g.gap t m
  omega

theorem near {t s : Nat} (h : t < s) : g.start t + 3 ≤ g.start s := by
  have := g.mono (show t+1 ≤ s by omega)
  have := g.bounds t
  omega

theorem residue_sep {t j : Nat} (h : g.late t) (hj : 1 ≤ j) (hj' : j ≤ 2) :
    ¬ g.late (t+j) := by
  have hn := g.hn
  unfold late extra at *
  rw [← Nat.mod_add_mod]
  have le : t%n+j ≤ n := by omega
  by_cases e : t%n+j = n
  · rw [e,Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega : t%n+j < n)]; omega

theorem three (t : Nat) : g.start (t+3) ≤ g.start t + 10 := by
  have e := g.residue_sep (t:=t) (j:=1) (hj:=by decide) (hj':=by decide)
  have f := g.residue_sep (t:=t) (j:=2) (hj:=by decide) (hj':=by decide)
  have h := g.residue_sep (t:=t+1) (j:=1) (hj:=by decide) (hj':=by decide)
  rw [show t+3=t+2+1 by omega,step,show t+2=t+1+1 by omega,step,step]
  simp only [show t+1+1=t+2 by omega] at *
  split <;> split <;> split <;> first | omega | grind

theorem two (t : Nat) : g.start (t+2) ≤ g.start t+7 := by
  have h := g.residue_sep (t:=t) (j:=1) (hj:=by decide) (hj':=by decide)
  rw [show t+2=t+1+1 by omega,step,step]
  split <;> split <;> first | omega | grind

theorem pairs (t s : Nat) (hs : 0 < s) : g.start (t+(2*s+1)) ≤ g.start t + 7*s+3 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases zero : s = 0
    · subst s; exact g.three t
    have h := ih (by omega)
    have b := g.two (t+(2*s+1))
    rw [show t+(2*(s+1)+1) = t+(2*s+1)+2 by omega]
    omega

theorem span_bound (t s : Nat) (hs : 0 < s) :
    g.start (t+span n s) ≤ g.start t+(n+1)*s+3 := by
  have h := Nat.mul_le_mul_right s (show 7 ≤ n+1 by have := g.hn; omega)
  have f := g.pairs t s hs
  have l := g.gap t (((n+1)*s+3)/4)
  unfold span
  by_cases e : 2*s+1 ≤ ((n+1)*s+3)/4
  · rw [Nat.max_eq_right e]; omega
  · rw [Nat.max_eq_left (by omega)]; omega

end Layout
end URT
