import Normal
import Journal
import Mathlib.LinearAlgebra.Matrix.Rank

open Finset Matrix Complex
namespace CatalanHankel
variable {K : Type*} [Field K]

theorem diag_rank [DecidableEq K] (w z : K) (hw : w ≠ 0) (n : ℕ) :
    (w • arrow z n).rank = if z = 0 then n else n+1 := by
  have e : w • arrow z n = diagonal fun j : Fin (n+1) => if j = 0 then w*z else w := by
    ext i j
    by_cases h : i=j
    · subst i
      simp [arrow, mul_ite]
    simp [arrow,h]
  rw [e,rank_diagonal,Fintype.card_subtype]
  by_cases h : z=0
  · simp [h,hw,filter_ne',card_erase_of_mem]
  have p : ∀ j : Fin (n+1), (if j=0 then w*z else w) ≠ 0 :=
    fun j => by split; exact mul_ne_zero hw h; exact hw
  simp [h,p]

theorem rank_formula [CharZero K] [DecidableEq K] (a b w : K) (hw : w ≠ 0) (n : ℕ) :
    (hankel (literal w (seed a b)) (n+1)).rank =
      if U (2+w^2*b) n = 0 then n else n+1 := by
  obtain ⟨V,W,v,z,h⟩ := weighted_form a b w n
  have g := congrArg Matrix.rank h
  rw [rank_mul_eq_left_of_det_ne_zero W _ (by simp [z]),
    rank_mul_eq_right_of_det_ne_zero V _ (by simp [v]), diag_rank _ _ hw] at g
  simpa only [neg_eq_zero] using g

theorem rank_journal (k n : ℕ) :
    (journalMatrix k n).rank = if 3 ∣ n then n else n+1 := by
  classical
  have h : journalMatrix k n = hankel (literal I (seed (k : ℂ) 1)) (n+1) := by
    ext i j
    exact journal_formula k _
  rw [h,rank_formula _ _ _ I_ne_zero,I_sq,show (2:ℂ) + -1*1=1 by ring]
  simp only [pattern]

theorem no_pair (t : K) (m : ℕ) (h : U t m = 0) : U t (m+1) ≠ 0 := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    intro e
    rw [U,h,mul_zero,zero_sub,neg_eq_zero] at e
    exact ih e h

theorem translate (t : K) (m : ℕ) (h : U t m = 0) (n : ℕ) :
    U t (m+n) = U t (m+1) * U t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h,U]
  | one => simp [U]
  | more n ih0 ih1 =>
    rw [← Nat.add_assoc,U,Nat.add_assoc,ih1,ih0,U]
    ring

theorem zero_pattern (t : K) : ∃ d : ℕ, ∀ n, U t n = 0 ↔ d ∣ n := by
  classical
  by_cases h : ∃ m, 0 < m ∧ U t m = 0
  · let d := Nat.find h
    have e : 0 < d ∧ U t d = 0 := Nat.find_spec h
    refine ⟨d,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases r : n < d
      · have g : U t n = 0 ↔ n=0 := by
          refine ⟨fun hz => ?_, by rintro rfl; rw [U]⟩
          by_contra hn
          exact (Nat.find_min h r) ⟨Nat.pos_of_ne_zero hn,hz⟩
        rw [g]
        exact ⟨fun hn => hn ▸ dvd_zero d,fun hn => Nat.eq_zero_of_dvd_of_lt hn r⟩
      have eq : n = d + (n-d) := by omega
      have ind := ih (n-d) (by omega)
      conv => lhs; lhs; arg 2; rw [eq]
      rw [translate t d e.2,mul_eq_zero,or_iff_right (no_pair _ _ e.2),ind]
      exact (Nat.dvd_sub_iff_left (Nat.le_of_not_lt r) (dvd_refl d))
  refine ⟨0,?_⟩
  intro n
  rw [zero_dvd_iff]
  exact ⟨fun e => by by_contra hn; exact h ⟨n,Nat.pos_of_ne_zero hn,e⟩,by rintro rfl; rw [U]⟩

theorem rank_pattern [CharZero K] (b w : K) (hw : w ≠ 0) :
    ∃ d : ℕ, ∀ (a : K) (n : ℕ),
    (hankel (literal w (seed a b)) (n+1)).rank = if d ∣ n then n else n+1 := by
  classical
  obtain ⟨d,h⟩ := zero_pattern (2+w^2*b)
  exact ⟨d,fun a n => by rw [rank_formula _ _ _ hw]; simp only [h]⟩

end CatalanHankel
