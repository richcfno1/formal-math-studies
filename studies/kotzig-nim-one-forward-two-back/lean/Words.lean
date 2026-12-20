import Coordinates

namespace Kotzig
open Finset
noncomputable section
open scoped Classical

variable {n m a b k d : ℕ} {w v : List Bool}

def ones (k : ℕ) := List.replicate k true

theorem ones_start (k : ℕ) : ones (k+1) = true :: ones k := List.replicate_succ

theorem ones_end (k : ℕ) : ones (k+1) = ones k ++ [true] := List.replicate_add k 1 true

def tail : ℕ → List Bool
  | 0 => []
  | k+1 => tail k ++ [true,false]

theorem tail_start (t : ℕ) : tail (t+1) = true :: false :: tail t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (· ++ [true,false]) ih

theorem tail_end (t : ℕ) : ∃ L, tail (t+1) = L ++ [false] :=
  ⟨tail t ++ [true],by simp [tail]⟩

def Ending (w : List Bool) (t : ℕ) : Prop :=
  ∃ L, w = L ++ [false,false] ++ tail t

def Fence (w : List Bool) (b : Bool) (t : ℕ) : Prop :=
  (∃ B, w = b :: false :: B) ∧ Ending w t

variable {t : ℕ} {c : Bool} {B : List Bool}

theorem Ending.last (e : Ending w t) : ∃ L, w = L ++ [false] := by
  obtain ⟨L,rfl⟩ := e
  cases t with
  | zero => exact ⟨L ++ [false],by simp [tail]⟩
  | succ t =>
    obtain ⟨U,h⟩ := tail_end t
    exact ⟨L ++ [false,false] ++ U,by simp [h]⟩

theorem Ending.prefix (e : Ending w t) (c : Bool) :
    Fence (c :: false :: w) c t := by
  obtain ⟨L,rfl⟩ := e
  exact ⟨⟨_,rfl⟩, c :: false :: L, rfl⟩

theorem Ending.zero_shift (e : Ending (true :: B) t) :
    Fence (false :: false :: B) false t := by
  obtain ⟨L,h⟩ := e
  cases L with
  | nil => simp at h
  | cons x L =>
    simp only [List.cons_append,List.cons.injEq] at h
    exact ⟨⟨_,rfl⟩, false :: false :: L,by rw [h.2];rfl⟩

theorem front_loss (B : List Bool) (k : ℕ) :
    P ((false :: B) ++ ones (k+1) ++ [false]) ↔
    ¬ P ((false :: false :: false :: B) ++ ones k) := by
  have a : (false :: B) ++ ones (k+1) ++ [false] =
      false :: (B ++ ones (k+1) ++ [false]) := rfl
  have b : (false :: B) ++ ones (k+1) ++ [false] =
      ((false :: B) ++ ones k) ++ [true,false] := by rw [ones_end];simp
  rw [p_rules a b]
  simp

theorem one_rule (w : List Bool) (a : w = c :: false :: B)
    (e : ∃ L, w = L ++ [false]) :
    P (w ++ ones 1) ↔ (c = true → P ((false :: false :: false :: B) ++ ones 0)) := by
  obtain ⟨L,d⟩ := e
  have ha : w ++ ones 1 = c :: ((false :: B) ++ ones 1) := by rw [a];rfl
  have hb : w ++ ones 1 = L ++ [false,true] := by rw [d,List.append_assoc];rfl
  rw [p_rules ha hb, front_loss B 0]
  simp

theorem two_rule (w : List Bool) (a : w = c :: false :: B) (k : ℕ) :
    P (w ++ ones (k+2)) ↔
    (c = true → P ((false :: false :: false :: B) ++ ones (k+1))) ∧
      ¬ P ((true :: false :: w) ++ ones k) := by
  have ha : w ++ ones (k+2) = c :: ((false :: B) ++ ones (k+2)) := by rw [a];rfl
  have hb : w ++ ones (k+2) = (w ++ ones k) ++ [true,true] := by
    rw [ones_end,ones_end k];simp
  rw [p_rules ha hb, front_loss B (k+1)]
  simp

theorem last_pair (a : w = true :: false :: B) (e : ∃ L, w = L ++ [false]) : ¬ P w := by
  obtain ⟨L,d⟩ := e
  have q : ∃ R, false :: B = R ++ [false] := by
    rw [a] at d
    cases L with
    | nil => simp at d
    | cons x L => exact ⟨L,(List.cons.inj d).2⟩
  obtain ⟨R,r⟩ := q
  have u : P ((false :: B) ++ [false]) := by
    have z : (false :: B) ++ [false] = R ++ [false,false] := by rw [r]; simp
    rw [p_rules (w := (false :: B) ++ [false]) (B := B ++ [false]) (f := false) rfl z]
    simp
  exact fun p => (p_iff.mp p _ (.inl (by rw [a];exact one_iff.mpr ⟨rfl,rfl⟩))) u

theorem zero_base {t : ℕ} {w : List Bool} (a : ∃ B, w = false :: B) (e : Ending w t) :
    P w ↔ t % 2 = 0 := by
  obtain ⟨B,b⟩ := a
  obtain ⟨L,d⟩ := e
  cases t with
  | zero =>
    simp [tail] at d
    rw [p_rules b d]
    simp
  | succ t =>
    have x : w = (L ++ [false,false] ++ tail t) ++ [true,false] := by
      rw [d, tail, List.append_assoc (L ++ [false,false])]
    rw [p_rules b x]
    have k := zero_base (t := t)
      (w := false :: false :: (L ++ [false,false] ++ tail t))
      ⟨_,rfl⟩ ⟨false :: false :: L,rfl⟩
    simp only [k]
    simp
    omega

def zeros (k : ℕ) := List.replicate k false

theorem locks (k t : ℕ) :
    P (ones k ++ zeros (t+2)) ↔ k % 2 = 0 := by
  induction k generalizing t with
  | zero =>
    have a : ones 0 ++ zeros (t+2) = false :: zeros (t+1) := List.replicate_succ
    have z : ones 0 ++ zeros (t+2) = zeros t ++ [false,false] :=
      List.replicate_add t 2 false
    rw [p_rules a z]
    simp
  | succ k ih =>
    have a : ones (k+1) ++ zeros (t+2) = true :: (ones k ++ zeros (t+2)) := by
      rw [ones_start];rfl
    have z : ones (k+1) ++ zeros (t+2) = (ones (k+1) ++ zeros t) ++ [false,false] := by
      rw [List.append_assoc, show zeros (t+2) = zeros t ++ [false,false] from
        List.replicate_add t 2 false]
    have l : zeros (t+2) ++ [false] = zeros (t+1+2) := (List.replicate_add (t+2) 1 false).symm
    rw [p_rules a z,List.append_assoc,l,ih]
    simp
    omega

end
end Kotzig
