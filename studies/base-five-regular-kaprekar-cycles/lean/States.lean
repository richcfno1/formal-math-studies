import Borrow

noncomputable section
namespace Kaprekar
open Finset


structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def mass (u : Triple) := 2*u.a + u.b + u.c

def packed (s m : ℕ) (u : Triple) : Index :=
  ⟨s,m*u.a,m*u.b,m*u.a,m*u.c+s⟩

def Good (u : Triple) :=
  2 ≤ u.a ∧ 2 ≤ u.b ∧ 0 < u.c ∧ u.b%2 = 0 ∧ u.c%2 = 1 ∧
    (u.a%2 = 0 ∨ u.c < u.a)

def out (x y z w : ℕ) : Triple := ⟨x+z,2*y,w⟩

def move (u : Triple) :=
  let ⟨a,b,c⟩ := u
  if c < a then
    if c < b then out c (a-c) c (b-c)
    else out c (a-c) b (c-b)
  else
    if c < b then out a (c-a) a (b-c)
    else if c < a+b then out a (c-a) (a+b-c) (c-b)
    else if c < 2*a+b then out a b (c-a-b) (2*a+b-c)
    else out a b a (c-2*a-b)

def branch (a b c : ℕ) (v : Triple) : Prop :=
  (c < a ∧ c < b ∧ v = out (c) (a-c) (c) (b-c)) ∨
  (b < c ∧ c < a ∧ v = out (c) (a-c) (b) (c-b)) ∨
  (a < c ∧ c < b ∧ v = out (a) (c-a) (a) (b-c)) ∨
  (a < c ∧ b < c ∧ c < a+b ∧ v = out (a) (c-a) (a+b-c) (c-b)) ∨
  (a+b < c ∧ c < 2*a+b ∧ v = out (a) (b) (c-a-b) (2*a+b-c)) ∨
  (2*a+b < c ∧ v = out (a) (b) (a) (c-2*a-b))

variable {u v : Triple} {a b c s m : ℕ}

theorem packed_size (u : Triple) (s m : ℕ) :
    (packed s m u).size = m*mass u + 2*s := by
  simp only [packed,Index.size,mass]; ring

theorem packed_inj (s : ℕ) (h : 0 < m) : Function.Injective (packed s m) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ t
  simp [packed,Nat.mul_right_inj (by omega : m ≠ 0)] at t
  simp [t]

theorem Good.odd (h : Good u) : mass u % 2 = 1 := by unfold Good at h; unfold mass; omega

theorem Good.lower (h : Good u) : 7 ≤ mass u := by unfold Good at h; unfold mass; omega

theorem Good.regular (h : Good u) (t : 0 < s) (v : 0 < m) : (packed s m u).regular := by
  unfold Good at h
  have l := Nat.mul_pos v (show 0 < u.a by omega)
  have p := Nat.mul_pos v (show 0 < u.b by omega)
  have q := Nat.mul_pos v (show 0 < u.c by omega)
  simp only [packed,Index.regular]
  omega

theorem Good.primitive (h : Good u) (v : 0 < m) : (packed 1 m u).primitive :=
  ⟨h.regular (by decide) v,rfl⟩

theorem Good.branch (h : Good ⟨a,b,c⟩) :
    Kaprekar.branch a b c (move ⟨a,b,c⟩) := by
  simp only [Good] at h
  simp only [move,Kaprekar.branch]
  split_ifs <;> simp only [and_true] <;> omega

theorem step (h : Good u) : Good (move u) ∧ mass (move u) = mass u := by
  obtain ⟨a,b,c⟩ := u
  have t := h.branch
  generalize move _ = v at *
  simp only [Good] at h
  rcases t with ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,e2,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,rfl⟩ <;>
    simp only [Good,out,mass] <;> omega

theorem Good.iter (h : Good u) (k : ℕ) : Good (move^[k] u) ∧ mass (move^[k] u) = mass u := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step ih.1).1,(step ih.1).2.trans ih.2⟩

end Kaprekar
