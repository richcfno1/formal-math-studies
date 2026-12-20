import Counts

namespace Balance

open Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {w : Word d}

theorem box (p L T m : ℕ) (hL : 0 < L) (hT : L ≤ m*T) :
    ∃ q, 0 < q ∧ q ≤ m ∧ ∀ k, ¬(L*k+T ≤ q*p*T ∧ q*p*T+T ≤ L*(k+1)) := by
  have pos : 0 < T := by by_contra! e; rw [show T=0 by omega,mul_zero] at hT; omega
  let R (i : ℕ) := i*p*T % L
  let f (i : Fin (m+1)) : Fin m :=
    ⟨R i.val/T,(Nat.div_lt_iff_lt_mul pos).mpr ((Nat.mod_lt _ hL).trans_le hT)⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have e : R i.val/T = R j.val/T := congrArg Fin.val eq
  have ex : ∃ a b, b < a ∧ a ≤ m ∧ R a/T = R b/T := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun z => ne (Fin.ext z)) with z|z
    · exact ⟨j.val,i.val,z,by omega,e.symm⟩
    · exact ⟨i.val,j.val,z,by omega,e⟩
  obtain ⟨a,b,fst,last,same⟩ := ex
  have low : R b < R a+T ∧ R a < R b+T := by
    have e1 := Nat.mod_add_div (R a) T
    rw [same] at e1
    have e2 := Nat.mod_add_div (R b) T
    have := Nat.mod_lt (R a) pos
    have := Nat.mod_lt (R b) pos
    omega
  refine ⟨a-b,by omega,by omega,?_⟩
  intro k pair
  let A := a*p*T/L
  let B := b*p*T/L
  have zz : (a-b)*p*T + R b + L*B = R a + L*A := by
    rw [Nat.add_assoc,show R b + L*B = b*p*T from Nat.mod_add_div _ _,
      show R a + L*A = a*p*T from Nat.mod_add_div _ _,← Nat.add_mul,← Nat.add_mul,
      Nat.sub_add_cancel fst.le]
  rcases le_or_gt A (B+k) with l|l
  · have u := Nat.mul_le_mul_left L l
    rw [Nat.mul_add] at u
    omega
  · have u := Nat.mul_le_mul_left L (show B+(k+1) ≤ A by omega)
    rw [Nat.mul_add] at u
    omega

theorem fixed_multiple (x : Fin d) {i q : ℕ} (h : FixedCounts w x i q)
    {p : ℕ} (dv : q ∣ p) : FixedCounts w x i p := by
  have eq (j s : ℕ) : num w x (i+j*q) (s*q) = s*num w x i q := by
    induction s with
    | zero => simp [num]
    | succ s ih =>
      rw [Nat.succ_mul,num_cat,ih,Nat.add_assoc i,← Nat.add_mul,h,Nat.succ_mul]
  obtain ⟨k,rfl⟩ := dv
  intro j
  rw [Nat.mul_comm q k,← Nat.mul_assoc,eq]
  simpa using (eq 0 k).symm

/-- A letter missing the progression has an aligned period dividing
((m*p)+1)!, provided it occurs in every length m window. -/
theorem factorial_period (bal : Balanced w) (x : Fin d) {m i p : ℕ} (hp : 2 ≤ p)
    (hm : 0 < m) (full : ∀ j, 0 < num w x j m) (gap : ∀ j, w (i+j*p) ≠ x) :
    FixedCounts w x i (m*p+1).factorial := by
  let L := (m*p+1).factorial
  have pl : 0 < L := Nat.factorial_pos _
  have div : m ∣ L := Nat.dvd_factorial hm
    (Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ (by omega)))
  let base := num w x 0 m + 1
  have hT : L ≤ m*num w x 0 L := by
    have h := compare_total x (a:=1) (b:=base) (fun j => ⟨full j,bal x j 0 m⟩) div
    simpa using h.1
  obtain ⟨s,pos,le,avoid⟩ := box p L _ m pl hT
  have q2 : 2 ≤ s*p := le_trans hp (Nat.le_mul_of_pos_left _ pos)
  have qL := Nat.mul_le_mul_right p le
  apply fixed_multiple x (q:=s*p) _ (Nat.dvd_factorial (by omega) (by omega))
  by_contra bad
  have w' (j : ℕ) : w (i+j*(s*p)) ≠ x := by rw [← Nat.mul_assoc]; exact gap _
  obtain ⟨k,h⟩ := tight bal x q2 w' bad (L:=L)
    (Nat.dvd_factorial (by omega) (by omega)) (Nat.dvd_factorial (by omega) (by omega))
  exact avoid k h

end
end Balance
