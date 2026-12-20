import Charge
import Slopes

namespace Rainbow

variable {k : ℕ} {F : ℤ → Col}

theorem threeRegular {a b c : Col} (h : okay a b c) (p : inside a) (q : inside c)
    (x : cost a=4) (y : cost b=4) (z : cost c=4) :
    total a.x=2 ∧ total b.x=2 ∧ total c.x=2 := by
  have := relation h.1
  have := relation p
  have := relation q
  have := outsideBound h.2
  omega

def Line (k : ℕ) (F : ℤ → Col) := ∀ i : ℤ, 0 ≤ i → i+1 < k → cost (F i)=4

theorem normal (hk : 4 ≤ k) (h : Legal k F) (run : Line k F)
    (i : ℤ) (l : 0 ≤ i) (r : i+1 < k) : ∃ j : ℤ, F i=tile j := by
  apply perfect (h.2 i).1 _ (run i l r)
  have t (j : ℤ) (a : 1 ≤ j) (b : j+2 < k) :=
    threeRegular (h.2 j) (h.2 (j-1)).1 (h.2 (j+1)).1
      (run _ (by omega) (by omega)) (run _ (by omega) (by omega)) (run _ (by omega) (by omega))
  by_cases c : i=0
  · subst i
    exact (t 1 (by decide) (by omega)).1
  by_cases d : i+2 < k
  · exact (t i (by omega) d).2.1
  simpa using (t (i-1) (by omega) (by omega)).2.2

theorem onset (hk : 4 ≤ k) (h : Legal k F) (run : Line k F) :
    ∃ t e : ℤ, Direction e ∧ F 0=tile t ∧ F 1=tile (t+e) := by
  obtain ⟨i,a⟩ := normal hk h run 0 (by decide) (by omega)
  obtain ⟨j,b⟩ := normal hk h run 1 (by decide) (by omega)
  obtain ⟨l,c⟩ := normal hk h run 2 (by decide) (by omega)
  have d := (h.2 1).2
  norm_num at d
  rw [a,b,c] at d
  rcases slopes d with z|z
  · exact ⟨i,1,Or.inl rfl,a,b.trans (sameTile (by omega))⟩
  exact ⟨i,-1,Or.inr rfl,a,b.trans (sameTile (by omega))⟩

theorem follow (hk : 4 ≤ k) (h : Legal k F) (run : Line k F) {t e : ℤ}
    (_q : Direction e) (a : F 0=tile t) (b : F 1=tile (t+e))
    (i : ℤ) (l : 0 ≤ i) (r : i+2 < k) :
    F i=tile (t+i*e) ∧ F (i+1)=tile (t+i*e+e) := by
  lift i to ℕ using l
  induction i with
  | zero => simp [a,b]
  | succ j ih =>
    rw [Nat.cast_succ] at r ⊢
    obtain ⟨w,z⟩ := ih (by omega)
    obtain ⟨x,u⟩ := normal hk h run (j+1+1) (by omega) (by omega)
    have D := (h.2 (j+1)).2
    rw [add_sub_cancel_right,w,z,u] at D
    have V := slopes D
    rw [show t+(j+1)*e=t+j*e+e by ring]
    exact ⟨z,u.trans (sameTile (by unfold Direction at _q; omega))⟩

theorem boundary (hk : 4 ≤ k) (h : Legal k F) (run : Line k F) (p : cost (F (k-1)) ≤ 5)
    (even : k%2=0) : k%10=2 ∨ k%10=8 := by
  obtain ⟨t,e,q,a,b⟩ := onset hk h run
  obtain ⟨x,y⟩ := follow hk h run q a b (k-3) (by omega) (by omega)
  rw [show (k:ℤ)-3+1=k-2 by omega] at y
  let j : ℤ := t+(k-3)*e+e
  have L : subset (tile (j+e)).x (F (k-1)).x := by
    have s := (h.2 (k-2)).2
    rw [show (k:ℤ)-2-1=k-3 by omega,show (k:ℤ)-2+1=k-1 by omega,x,y,
      show t+(k-3)*e=j-e by dsimp [j]; ring] at s
    rw [←tileDiff j e q]
    simpa only [sub_add_cancel] using (residue s).1
  have R : subset (tile (t+2+ -e)).x (F (k-1)).x := by
    have s := (h.2 k).2
    have c := h.1 0
    rw [zero_add,a,turn_tile] at c
    rw [c,add_comm (k:ℤ) 1,h.1,b,turn_tile,show t+e+2=t+2- -e by ring] at s
    rw [←tileDiff (t+2) (-e) (by unfold Direction at *; omega)]
    exact (residue s).2
  have v := relation (h.2 (k-1)).1
  have z : total (F (k-1)).x ≤ 3 := by omega
  dsimp [j] at L
  rcases q with rfl|rfl
  · simp only [mul_one] at L
    have T := close L R (by omega) z
    omega
  simp only [mul_neg,mul_one] at L
  have T := close L R (by omega) z
  omega

theorem lower (hk : 4 ≤ k) (par : k%2=0) (r : k%10 ≠ 2) (s : k%10 ≠ 8)
    {w : ℕ} (a : Attains k w) : 4*k+2 ≤ w := by
  by_contra m
  obtain ⟨g,h,rfl⟩ := columns.mp a
  obtain ⟨b,o,j⟩ := regularRun hk h (by omega)
  let H := fun i => g (o+i)
  have p : Legal k H := by
    refine ⟨fun i => ?_,fun i => ?_⟩
    · dsimp [H]
      rw [←add_assoc,h.1]
    dsimp [H]
    rw [←add_assoc,←add_sub_assoc]
    exact h.2 _
  exact (boundary hk p j (b _) par).elim r s

end Rainbow
