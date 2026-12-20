import Complexity

namespace SixN
open scoped Classical

variable {u v : Stream} {m p q : Nat} {e : Bool}

theorem Closes.congr (c : Closes u m p e) (r : ∀ i<p, v i=u i) :
    Closes v m p e := by
  have mp := c.1
  refine ⟨mp,?_,?_⟩
  · intro i j a
    rw [r i (by omega),r j (by omega)]
    exact c.2.1 i j a
  intro w q h b z
  exact c.2.2 w q h b (fun i hi => (z i hi).trans (r i (by omega)))

theorem Closes.unique (a : Closes u m p e) (b : Closes v m q e)
    (same : ∀ i≤m, u i=v i) :
    p=q ∧ ∀ i<p, u i=v i := by
  have le := a.2.2 v q b.1 b.2.1 (fun i hi => (same i hi).symm)
  have ge := b.2.2 u p a.1 a.2.1 same
  have top := a.upper
  refine ⟨by omega,?_⟩
  intro i hi
  by_cases y : i≤m
  · exact same i y
  rw [a.2.1 i (p-1-i) (by omega),b.2.1 i (p-1-i) (by omega),same _ (by omega)]

theorem Closes.exists_extension (u : Stream) (m : Nat) (e : Bool) :
    ∃ v p, Closes v m p e ∧ ∀ i≤m, v i=u i := by
  have ex : ∃ p, m<p ∧ ∃ v, Mirror v p e ∧ ∀ i≤m, v i=u i := by
    refine ⟨2*m+2,by omega,fun i => if i≤m then u i else (u (2*m+1-i) ^^ e),?_,
      fun _ h => ite_eq_left h⟩
    intro i j eq
    dsimp only
    rw [show 2*m+1-i=j by omega,show 2*m+1-j=i by omega]
    split <;> split <;> first | omega | simp
  obtain ⟨l,w,h,r⟩ := Nat.find_spec ex
  refine ⟨w,Nat.find ex,⟨l,h,?_⟩,r⟩
  intro v q b a z
  exact Nat.find_min' ex ⟨b,v,a,fun i hi => (z i hi).trans (r i hi)⟩

structure Stage where
  word : Stream
  len : Nat

def Goes (x : Stage) (d e : Bool) (y : Stage) :=
  Closes y.word x.len y.len e ∧ y.word x.len=d ∧ ∀ i<x.len, y.word i=x.word i

theorem can_step (x : Stage) (d e : Bool) : ∃ y, Goes x d e y := by
  obtain ⟨w,p,h,r⟩ := Closes.exists_extension (fun i => if i=x.len then d else x.word i)
    x.len e
  refine ⟨⟨w,p⟩,h,?_,?_⟩
  · simpa using r x.len (Nat.le_refl _)
  · intro i hi
    exact (r i (by omega)).trans (ite_eq_right (by omega))

noncomputable def grow (d e : Stream) : Nat → Stage
  | 0 => ⟨fun _ => false,0⟩
  | k+1 => Classical.choose (can_step (grow d e k) (d k) (e k))

theorem grows (d e : Stream) (k : Nat) :
    Goes (grow d e k) (d k) (e k) (grow d e (k+1)) := by
  rw [grow]
  exact Classical.choose_spec _

theorem reached (d e : Stream) (k : Nat) : k≤(grow d e k).len := by
  induction k with
  | zero => omega
  | succ k ih => have := (grows d e k).1.1; omega

theorem stable_prefix (d e : Stream) {i j k : Nat}
    (kj : k≤j) (hi : i<(grow d e k).len) :
    i<(grow d e j).len ∧ (grow d e j).word i=(grow d e k).word i := by
  induction j, kj using Nat.le_induction with
  | base => exact ⟨hi,rfl⟩
  | succ j _ ih =>
    have r := grows d e j
    exact ⟨Nat.lt_trans ih.1 r.1.1,(r.2.2 i ih.1).trans ih.2⟩

noncomputable def generated (d e : Stream) : Stream :=
  fun i => (grow d e (i+1)).word i

theorem agrees (d e : Stream) (k i : Nat) (h : i<(grow d e k).len) :
    generated d e i=(grow d e k).word i := by
  rcases Nat.le_total k (i+1) with a|a
  · exact (stable_prefix d e a h).2
  exact (stable_prefix d e a (reached d e _)).2.symm

theorem construction (d e : Stream) : Directed (generated d e) d e (fun k => (grow d e k).len) := by
  refine ⟨rfl,?_⟩
  intro k
  have r := grows d e k
  exact ⟨(agrees d e (k+1) _ r.1.1).trans r.2.1,r.1.congr (agrees d e (k+1))⟩

end SixN
