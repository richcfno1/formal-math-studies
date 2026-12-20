import Cone

noncomputable section
namespace Leaf
open Polynomial Finset

variable {n : ℕ}

def increment (p : Points n) := p.1 n - p.1 (n-1)

theorem recover (h : 0 < n) (p : Points n) (i : ℕ) (b : i ≤ n) :
    p.1 i = model (entries p) (p.1 0) (increment p) i := by
  let x := model (entries p) (p.1 0) (increment p)
  have d (j : ℕ) (u : j ≤ n-1) : p.1 (j+1) - p.1 j = x (j+1) - x j := by
    induction u using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_add_cancel h]
      exact (last _ _ _ h).symm
    | of_succ k hk ih =>
      let r : Fin n := ⟨k+1,by omega⟩
      have g : row n x (k+1) = row n p.1 (k+1) :=
        (inside _ _ _ r (by simp [r])).trans (entries_row _ r)
      simp only [row,Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false] at g
      omega
  induction i with
  | zero => exact (zero _ _ _).symm
  | succ i ih =>
    change _ = x _
    have e : p.1 i = x i := ih (by omega)
    have l := d i (by omega)
    omega

theorem closure (h : 0 < n) (p : Points n) :
    (n:ℤ)*increment p + moment (entries p) = 0 := by
  have e := recover h p n le_rfl
  rw [end_value _ _ _ _ le_rfl,p.2.1 _ le_rfl] at e
  omega

theorem weight (h : 0 < n) (p : Points n) : p.1 0 = (mass (entries p) : ℤ) := by
  have e := origin (entries p) (p.1 0) (increment p) h (closure h p)
  have g := entries_row p ⟨0,h⟩
  change (entries p ⟨0,h⟩ : ℤ) = row n p.1 0 at g
  simp only [row,ite_true] at e g
  rw [← recover h p 0 (by omega), ← recover h p (n-1) (by omega),
      ← recover h p 1 (by omega)] at e
  omega

def encode (h : 0 < n) (p : Points n) : Vectors n :=
  ⟨entries p, by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨-increment p,?_⟩
    rw [mul_neg]
    have := closure h p
    omega⟩

theorem injective (h : 0 < n) : Function.Injective (encode h) := by
  intro p q e
  have t : entries p = entries q := congrArg Subtype.val e
  have u : p.1 0 = q.1 0 := by rw [weight h p,weight h q,t]
  have v : increment p = increment q := by
    have a := closure h p
    rw [t] at a
    apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by omega)
    have b := closure h q
    omega
  apply Subtype.ext
  funext i
  by_cases b : i ≤ n
  · rw [recover h p i b,recover h q i b,t,u,v]
  rw [p.2.1 i (by omega),q.2.1 i (by omega),u]

theorem surjective (h : 0 < n) : Function.Surjective (encode h) := by
  rintro ⟨c,hc⟩
  obtain ⟨t,ht⟩ := Int.natCast_dvd_natCast.mpr hc
  let s := (mass c : ℤ)
  let y := model c s (-t)
  let x (i : ℕ) := y (min i n)
  have xn : y n = s := by
    unfold y
    rw [end_value _ _ _ _ le_rfl,ht]
    ring
  have eq (i : ℕ) (hi : i ≤ n) : x i = y i := by simp [x,min_eq_left hi]
  have r (j : Fin n) : row n x j.val = (c j : ℤ) := by
    have b := j.isLt
    have e : row n x j.val = row n y j.val := by
      rw [row,row,eq 0 (by omega),eq 1 (by omega),eq (n-1) (by omega),eq j.val b.le,
        eq (j.val-1) (by omega),eq (j.val+1) b]
    rw [e]
    by_cases u : j.val = 0
    · have g : j = ⟨0,h⟩ := Fin.ext u
      subst j
      exact (origin _ _ _ h (by rw [ht]; ring)).trans (by simp [s])
    exact inside _ _ _ j u
  have g : ∀ i, n ≤ i → x i = x 0 := by
    intro i hi
    simpa [x,min_eq_right hi,y,zero] using xn
  let p : Points n := ⟨x,g,fun i hi => (r ⟨i,hi⟩).symm ▸ Int.natCast_nonneg _⟩
  refine ⟨p,Subtype.ext ?_⟩
  funext j
  change (row n x j.val).toNat = c j
  rw [r,Int.toNat_natCast]

def coordinates (h : 0 < n) : Points n ≃ Vectors n :=
  Equiv.ofBijective (encode h) ⟨injective h,surjective h⟩
end Leaf
