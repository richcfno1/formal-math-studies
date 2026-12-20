import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Cera
open Finset Filter Topology

abbrev Sequence := ℕ → ℤ

structure Lucas (P Q : ℤ) (U : Sequence) : Prop where
  zero : U 0 = 0
  one : U 1 = 1
  step : ∀ n, U (n+2) = P*U (n+1)-Q*U n

def Regular (P Q : ℤ) (U : Sequence) : Prop :=
  Lucas P Q U ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P.gcd Q = 1 ∧ ∀ n : ℕ, 0 < n → U n ≠ 0

def DeltaRegular (P Q : ℤ) (U : Sequence) : Prop := Regular P Q U ∧ P^2-4*Q ≠ 0

def Appears (U : Sequence) (p : ℕ) : Prop := ∃ n > 0, p ∣ (U n).natAbs

def Ranked (U : Sequence) (p : ℕ) : Prop :=
  ∀ i : ℕ, ∃ d > 0, ∀ n, p^(i+1) ∣ (U n).natAbs ↔ d ∣ n

variable {P Q : ℤ} {U : Sequence} {p d r : ℕ}

theorem cancel (h : d.Coprime P.natAbs) (he : (d:ℤ) ∣ P*Q) : (d:ℤ) ∣ Q := by
  rw [Int.natCast_dvd,Int.natAbs_mul] at he
  exact Int.natCast_dvd.mpr (h.dvd_of_dvd_mul_left he)

theorem Lucas.coprime (h : Lucas P Q U) (hg : P.gcd Q = 1)
    (hp : p.Prime) (ha : Appears U p) : p.Coprime Q.natAbs := by
  rw [hp.coprime_iff_not_dvd]
  intro hq
  have h₁ : p.Coprime P.natAbs := (show Q.natAbs.Coprime P.natAbs from
    Nat.Coprime.symm hg).of_dvd_left hq
  have h₂ (n : ℕ) : ¬(p:ℤ) ∣ U (n+1) := by
    induction n with
    | zero => rw [zero_add,h.one,Int.natCast_dvd];exact hp.not_dvd_one
    | succ n ih =>
      rw [h.step n,dvd_sub_left (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hq) _)]
      exact fun he => ih (cancel h₁ he)
  obtain ⟨_|n,hn,hu⟩ := ha
  · omega
  exact h₂ n (Int.natCast_dvd.mpr hu)

theorem Lucas.back (h : Lucas P Q U) (hc : d.Coprime Q.natAbs) (n r : ℕ)
    (h₁ : U (n+1) ≡ U (r+(n+1)) [ZMOD (d:ℤ)])
    (h₂ : U (n+2) ≡ U (r+(n+2)) [ZMOD (d:ℤ)]) :
    U n ≡ U (r+n) [ZMOD (d:ℤ)] := by
  have ht := (h₁.mul_left P).sub h₂
  rw [h.step n,← add_assoc r n 2,h.step (r+n),add_assoc r n 1,
    sub_sub_cancel,sub_sub_cancel,Int.modEq_iff_dvd,← mul_sub] at ht
  exact Int.modEq_iff_dvd.mpr (cancel hc ht)

theorem Lucas.reduce (h : Lucas P Q U) (hc : d.Coprime Q.natAbs) (n r : ℕ)
    (h₁ : U n ≡ U (r+n) [ZMOD (d:ℤ)])
    (h₂ : U (n+1) ≡ U (r+(n+1)) [ZMOD (d:ℤ)]) : (d:ℤ) ∣ U r := by
  induction n with
  | zero =>
    rw [add_zero,h.zero] at h₁
    exact Int.modEq_zero_iff_dvd.mp h₁.symm
  | succ n ih => exact ih (h.back hc n r h₁ h₂) h₁

theorem Lucas.period (h : Lucas P Q U) (hd : 0 < d) (hc : d.Coprime Q.natAbs) :
    ∃ n > 0, (d:ℤ) ∣ U n := by
  have : NeZero d := ⟨hd.ne'⟩
  let f := fun n => ((U n:ZMod d),(U (n+1):ZMod d))
  obtain ⟨i,j,hi,he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with ht | ht
    · exact ⟨i,j,ht,he⟩
    · exact ⟨j,i,ht,he.symm⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm] at hr
  rw [hr] at he
  refine ⟨r,by omega,h.reduce hc i r ?_ ?_⟩
  · exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst he)
  · rw [← add_assoc]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd he)

theorem Lucas.adjacent (h : Lucas P Q U) (hp : p.Prime)
    (hc : p.Coprime Q.natAbs) (n : ℕ) (he : (p:ℤ) ∣ U n) :
    p.Coprime (U (n+1)).natAbs := by
  rw [hp.coprime_iff_not_dvd,← Int.natCast_dvd]
  induction n with
  | zero => rw [zero_add,h.one,Int.natCast_dvd];exact hp.not_dvd_one
  | succ n ih =>
    rw [h.step n,dvd_sub_right (dvd_mul_of_dvd_right he _)]
    exact fun ht => ih (cancel hc ht) he

theorem Lucas.shift (h : Lucas P Q U) (he : (d:ℤ) ∣ U r) (n : ℕ) :
    U (r+n) ≡ U (r+1)*U n [ZMOD (d:ℤ)] := by
  induction n using Nat.twoStepInduction with
  | zero => rw [add_zero,h.zero,mul_zero,Int.modEq_zero_iff_dvd];exact he
  | one => rw [h.one,mul_one]
  | more n h₁ h₂ =>
    rw [← add_assoc,h.step,h.step n,add_assoc]
    convert (h₂.mul_left P).sub (h₁.mul_left Q) using 1
    ring

theorem rank_of_period {f : ℕ → Prop} [DecidablePred f] (h₀ : f 0)
    (h : ∃ n > 0, f n) (hf : ∀ r, f r → ∀ n, f (r+n) ↔ f n) :
    ∃ d > 0, ∀ n, f n ↔ d ∣ n := by
  let d := Nat.find h
  obtain ⟨hd,he⟩ : 0 < d ∧ f d := Nat.find_spec h
  refine ⟨d,hd,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : d ≤ n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hf d he,ih k (by omega),Nat.dvd_add_right (dvd_refl d)]
    · cases n with
      | zero => exact iff_of_true h₀ (dvd_zero _)
      | succ n =>
        exact iff_of_false (fun ht => hn (Nat.find_min' h ⟨by omega,ht⟩))
          (fun ht => hn (Nat.le_of_dvd (by omega) ht))

theorem Lucas.ranked (h : Lucas P Q U) (hg : P.gcd Q = 1)
    (hp : p.Prime) (ha : Appears U p) : Ranked U p := by
  have hc := h.coprime hg hp ha
  intro i
  let d := p^(i+1)
  have hd : 0 < d := pow_pos hp.pos _
  have hs := h.period hd (hc.pow_left _)
  simp_rw [← Int.natCast_dvd]
  refine rank_of_period (by rw [h.zero];exact dvd_zero _) hs ?_
  intro r hr n
  have hp' : (p:ℤ) ∣ U r := Int.natCast_dvd.mpr
    (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) (Int.natCast_dvd.mp hr))
  rw [(h.shift hr n).dvd_iff]
  exact ⟨fun ht => cancel ((h.adjacent hp hc r hp').pow_left _) ht,
    fun ht => dvd_mul_of_dvd_right ht _⟩

end Cera
