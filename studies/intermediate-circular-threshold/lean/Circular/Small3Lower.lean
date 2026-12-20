import Std

/-!
# Unavoidable exponent 7/4 on three letters

Build a word from its right end, renaming the last two distinct letters
0 and 1. When prepending a letter, a new forbidden factor must start at
that letter. The finite search tests only the shortest offending length
for each possible period. A successful search is converted to a witness
in the original stream.
-/

namespace Small
namespace Ternary

/-- Test a prefix of length p + ceil(3p/4) for period p. -/
def forbidden (s : List (Fin 3)) : Bool :=
  (List.range (s.length*4/7)).any fun d =>
    let p := d+1
    let t := (3*p+3)/4
    (List.range t).all fun i => s.getD i 0 == s.getD (p+i) 0

/-- Every word obtained by prepending n letters contains a forbidden factor. -/
def covers : Nat → List (Fin 3) → Bool
  | 0, s => forbidden s
  | n+1, s => forbidden s ||
      (covers n (0::s) && covers n (1::s) && covers n (2::s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_search : covers 37 [0,1] = true := by decide +kernel

def Witness (w : Nat → Fin 3) : Prop :=
  ∃ i r p : Nat, i+r ≤ 39 ∧ 0 < p ∧ p ≤ r ∧
    (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ 7*p ≤ 4*r

theorem forbidden_sound (s : List (Fin 3)) (n : Nat) (w : Nat → Fin 3)
    (h : forbidden s = true) (len : n+s.length = 39)
    (read : ∀ i, i < s.length → s.getD i 0 = w (n+i)) : Witness w := by
  obtain ⟨d,hd,ht⟩ := List.any_eq_true.mp h
  have bound := List.mem_range.mp hd
  let p := d+1
  let t := (3*p+3)/4
  have fits : p+t ≤ s.length := by omega
  refine ⟨n,p+t,p,by omega,by omega,by omega,?_,by omega⟩
  intro j hj
  have eq := beq_iff_eq.mp (List.all_eq_true.mp ht j
    (List.mem_range.mpr (show j < t by omega)))
  change s.getD j 0 = s.getD (p+j) 0 at eq
  rw [read j (by omega),read (p+j) (by omega),← Nat.add_assoc] at eq
  exact eq

theorem covers_sound (w : Nat → Fin 3) (n : Nat) (s : List (Fin 3))
    (h : covers n s = true) (len : n+s.length = 39)
    (read : ∀ i, i < s.length → s.getD i 0 = w (n+i)) : Witness w := by
  induction n generalizing s with
  | zero => exact forbidden_sound s 0 w h len read
  | succ n ih =>
    rw [covers,Bool.or_eq_true] at h
    rcases h with h | h
    · exact forbidden_sound s (n+1) w h len read
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    apply ih (w n :: s)
    · have cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases cases (w n) with e | e | e
      · rw [e]; exact h.1.1
      · rw [e]; exact h.1.2
      · rw [e]; exact h.2
    · rw [List.length_cons]
      omega
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getD_cons_succ,show n+i.succ = n.succ+i by omega]
        rw [List.length_cons] at hi
        exact read i (by omega)

def rename (a b x : Fin 3) : Fin 3 :=
  if x = a then 0 else if x = b then 1 else 2

theorem rename_inj : ∀ a b x y, a ≠ b → rename a b x = rename a b y → x = y := by
  decide +kernel

end Ternary

open Ternary in
theorem lower3 (w : Nat → Fin 3) :
    ∃ i r p : Nat, i+r ≤ 39 ∧ 0 < p ∧ p ≤ r ∧
      (∀ j, j+p < r → w (i+j) = w (i+p+j)) ∧ 7*p ≤ 4*r := by
  by_cases h : w 37 = w 38
  · refine ⟨37,2,1,by decide,by decide,by decide,?_,by decide⟩
    intro j hj
    rw [show j = 0 by omega]
    exact h
  let v := fun i => rename (w 37) (w 38) (w i)
  have read : ∀ i, i < [0,1].length → ([0,1] : List (Fin 3)).getD i 0 = v (37+i) := by
    intro i hi
    have cases : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases cases with rfl | rfl
    · change (0 : Fin 3) = rename (w 37) (w 38) (w 37)
      simp [rename]
    · change (1 : Fin 3) = rename (w 37) (w 38) (w 38)
      simp [rename, Ne.symm h]
  obtain ⟨i,r,p,len,hp,hr,he,ht⟩ := covers_sound v 37 [0,1] finite_search rfl read
  exact ⟨i,r,p,len,hp,hr,fun j hj => rename_inj _ _ _ _ h (he j hj),ht⟩

end Small
