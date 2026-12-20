import URT.Basic

namespace URT

/-- A forbidden repetition contained in the first n letters. -/
def Hit {k : Nat} (u : Nat → Fin k) (n : Nat) : Prop :=
  ∃ i p r, 0 < r ∧ r ≤ p ∧ (Fwd u i p r ∨ Rev u i p r) ∧ p ≤ (k-2)*r ∧ i+p+r ≤ n

namespace Window

variable {k : Nat} {u : Nat → Fin k} {i : Nat}

/-- Disallow only one- and two-letter arms within the first k+4 letters. -/
def Avoid (u : Nat → Fin k) : Prop :=
  ∀ i p r, 0 < r → r ≤ 2 → r ≤ p → (Fwd u i p r ∨ Rev u i p r) →
    p ≤ (k-2)*r → i+p+r ≤ k+4 → False

theorem separated (h : Avoid u) {x y : Nat} (e : x < y) (b : y < k+4)
    (v : y ≤ x+(k-2)) : u x ≠ u y := by
  intro a
  apply h x (y-x) 1 (by decide) (by decide) (by omega) (Or.inl ?_)
    (by rw [Nat.mul_one]; omega) (by omega)
  intro j l
  rw [show j=0 by omega,Nat.add_zero,Nat.add_zero,show x+(y-x)=y by omega]
  exact a

theorem noPair (hk : 4 ≤ k) (h : Avoid u) {p : Nat} (b : i+p+2 ≤ k+4)
    (m : p=k-1 ∨ p=k) :
    ¬ ((u i = u (i+p) ∧ u (i+1) = u (i+p+1)) ∨
       (u i = u (i+p+1) ∧ u (i+1) = u (i+p))) := by
  intro e
  apply h i p 2 (by decide) (by decide) (by omega) ?_ (by omega) (by omega)
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · left
    intro j t
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact x
    exact y
  right
  intro j t
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · exact x
  exact y

/-- R marks a repeat at the two ends of a length-k window. -/
def R (u : Nat → Fin k) (i : Nat) : Prop := u i = u (i+(k-1))

theorem full (hk : 4 ≤ k) (h : Avoid u) (b : i ≤ 2) (a : ¬R u i) (c : Fin k) :
    ∃ j, j < k ∧ u (i+j) = c := by
  let S := (List.range k).map (fun j => u (i+j))
  have n : S.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro x y t v e
    simp only [S,List.length_map,List.length_range] at t v
    simp only [S,List.getElem_map,List.getElem_range] at e
    by_cases p : x<y
    · by_cases l : y ≤ x+(k-2)
      · exact (separated h (by omega) (by omega) (by omega) e).elim
      rw [show x=0 by omega,show y=k-1 by omega] at e
      exact (a e).elim
    by_cases j : y<x
    · by_cases l : x ≤ y+(k-2)
      · exact (separated h (by omega) (by omega) (by omega) e.symm).elim
      rw [show y=0 by omega,show x=k-1 by omega] at e
      exact (a e.symm).elim
    omega
  have p : c ∈ S := by
    by_cases j : c ∈ S
    · exact j
    have l := (List.nodup_cons.mpr ⟨j,n⟩).length_le_of_subset
      (show c::S ⊆ List.finRange k from fun {_} _ => List.mem_finRange _)
    simp [S] at l
    omega
  simpa [S] using p

/-- Two adjacent repeats give a direct repetition of period k-1. -/
theorem adjacent (hk : 4 ≤ k) (h : Avoid u) (b : i ≤ 3) (a : R u i) : ¬R u (i+1) := by
  intro j
  apply noPair hk h (i:=i) (p:=k-1) (by omega) (Or.inl rfl) (Or.inl ⟨a,?_⟩)
  rw [show i+(k-1)+1=i+1+(k-1) by omega]
  exact j

/-- If neither window repeats, the two intervening letters must be the
first two letters of the first window, in some order. -/
theorem twoApart (hk : 4 ≤ k) (h : Avoid u) (b : i ≤ 2) (a : ¬R u i) : R u (i+2) := by
  by_cases t : R u (i+2)
  · exact t
  obtain ⟨x,l,e⟩ := full hk h b a (u (i+k))
  obtain ⟨y,m,f⟩ := full hk h b a (u (i+k+1))
  have v : x ≤ 1 := by
    by_cases p : 2 ≤ x
    · exact (separated h (by omega) (by omega) (by omega) e).elim
    omega
  have z : y ≤ 1 := by
    by_cases p : 3 ≤ y
    · exact (separated h (by omega) (by omega) (by omega) f).elim
    by_cases q : y=2
    · rw [q,show i+k+1=i+2+(k-1) by omega] at f
      exact (t f).elim
    omega
  have r : x ≠ y := by
    intro g
    rw [g] at e
    exact separated h (by omega) (by omega) (by omega) (e.symm.trans f)
  exfalso
  apply noPair hk h (i:=i) (p:=k) (by omega) (Or.inr rfl)
  rcases show (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨e,f⟩
  exact Or.inr ⟨f,e⟩

theorem impossible (hk : 4 ≤ k) (h : Avoid u) : False := by
  have t (i : Nat) (b : i ≤ 1) : R u i := by
    by_cases d : R u i
    · exact d
    have v := twoApart hk h (by omega : i ≤ 2) d
    have z : ¬R u (i+1) :=
      fun j => adjacent hk h (by omega : i+1 ≤ 3) j v
    exact (adjacent hk h (by omega : i+2 ≤ 3) v (twoApart hk h (by omega) z)).elim
  exact adjacent hk h (by decide : 0 ≤ 3) (t 0 (by decide)) (t 1 (by decide))

end Window

theorem prefix_lower (k : Nat) (hk : 4 ≤ k) (u : Nat → Fin k) :
    ∃ i p r, 0 < r ∧ r ≤ 2 ∧ r ≤ p ∧ (Fwd u i p r ∨ Rev u i p r) ∧
      p ≤ (k-2)*r ∧ i+p+r ≤ k+4 := by
  apply Classical.byContradiction
  intro h
  exact Window.impossible hk (u:=u) fun i p r a b c d e f => h ⟨i,p,r,a,b,c,d,e,f⟩

theorem lower (k : Nat) (hk : 4 ≤ k) : Lower k := by
  intro u
  obtain ⟨i,p,r,a,_,b,c,d,_⟩ := prefix_lower k hk u
  exact ⟨i,p,r,a,b,c,d⟩

namespace Window

/-- A prefix witnessing sharpness. After 0,...,k-2 write 0,k-1,1,3.
When k=4 the last letter must be 0. Values beyond this prefix are immaterial. -/
def code (k x : Nat) : Nat :=
  if x < k-1 then x else if x=k-1 then 0 else if x=k then k-1 else
  if x=k+1 then 1 else if k=4 then 0 else 3

def exampleWord (k : Nat) (hk : 4 ≤ k) (x : Nat) : Fin k :=
  ⟨code k x,by unfold code; split <;> repeat' first | omega | split⟩

theorem collisions (hk : 4 ≤ k) {x y : Nat} (a : x < y) (b : y < k+3)
    (e : exampleWord k hk x = exampleWord k hk y) :
    (x=0 ∧ y=k-1) ∨ (x=1 ∧ y=k+1) ∨ (x=3 ∧ y=k+2) ∨ (k=4 ∧ x=0 ∧ y=k+2) := by
  have f : code k x=code k y := congrArg Fin.val e
  unfold code at f
  repeat' first | omega | split at f

theorem exampleFree (k : Nat) (hk : 4 ≤ k) : ¬Hit (exampleWord k hk) (k+3) := by
  rintro ⟨i,p,r,u,v,t,c,m⟩
  by_cases z : r=1
  · subst r
    rw [Nat.mul_one] at c
    rcases t with t|t
    · have e := collisions hk (by omega) (by omega) (t 0 (by omega))
      omega
    have e := collisions hk (by omega) (by omega) (t 0 (by omega))
    omega
  rcases t with t|t
  · have e := collisions hk (by omega) (by omega) (t 0 (by omega))
    have f := collisions hk (by omega) (by omega) (t 1 (by omega))
    omega
  have e := collisions hk (by omega) (by omega) (t 0 (by omega))
  have f := collisions hk (by omega) (by omega) (t 1 (by omega))
  by_cases j : r=2
  · subst r; omega
  have g := collisions hk (by omega) (by omega) (t 2 (by omega))
  omega

end Window

/-- Exact finite threshold under the same nonoverlap and exponent conditions. -/
theorem prefix_exact (k : Nat) (hk : 4 ≤ k) (n : Nat) :
    (∀ u : Nat → Fin k, Hit u n) ↔ k+4 ≤ n := by
  constructor
  · intro h
    by_cases q : k+4 ≤ n
    · exact q
    obtain ⟨i,p,r,a,b,c,d,e⟩ := h (Window.exampleWord k hk)
    exact (Window.exampleFree k hk ⟨i,p,r,a,b,c,d,by omega⟩).elim
  intro q u
  obtain ⟨i,p,r,a,_,b,c,d,e⟩ := prefix_lower k hk u
  exact ⟨i,p,r,a,b,c,d,by omega⟩

end URT
