import Interpolate

/-! On a surviving scan, crossing a multiple of p is irreversible.
This turns a finite upper wall into a final output truncation. -/
namespace WeylWalk
open Step Finset

variable {p N i s : ℕ} {w v : Word}

theorem barrier (hp : p.Prime) (h : p ∣ N) (hi : N ≤ i)
    (ha : Alive p 0 w i) : N ≤ target w i := by
  induction w generalizing i with
  | nil => exact hi
  | cons a w ih =>
    obtain ⟨ht,hu⟩ := (alive_cons hp).mp ha
    apply ih _ hu
    cases a with
    | U => simp only [next]; omega
    | D =>
      have hn : N ≠ i := by rintro rfl;exact ht h
      simp only [next];omega

theorem cross (hp : p.Prime) (h : p ∣ N) (hi : i < N) (w : Word) :
    Alive p N w i ↔ Alive p 0 w i ∧ target w i < N := by
  induction w generalizing i with
  | nil => simp [Alive,target,gain,hp.not_dvd_one,hi]
  | cons a w ih =>
    rw [alive_cons hp,alive_cons hp,target]
    cases a with
    | U =>
      rcases (show i+1 ≤ N by omega).eq_or_lt with he|he
      · simp only [weight,next,he,dvd_refl,ite_true,dvd_zero,not_true_eq_false,false_and,
          false_iff,not_and]
        intro e
        exact (barrier hp h le_rfl e.2).not_gt
      have hj := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) he
      simp [weight,next,hj,ih he,hp.not_dvd_one]
    | D =>
      simp only [next,weight,ih (show i-1 < N by omega),and_assoc]

theorem live_gain (hp : p.Prime) (ha : Alive p N w i) :
    gain N w i = gain 0 w i := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ht,hu⟩ := (alive_cons hp).mp ha
    rw [gain,gain,ih hu]
    cases a
    · have he : ¬N ∣ i+1 := fun e => by simp [weight,e] at ht
      simp [weight,he]
    rfl

def window (p N s : ℕ) := (range p).filter (fun i => N = 0 ∨ i+s < N)

theorem window_iff : i ∈ window p N s ↔ i < p ∧ (N = 0 ∨ i+s < N) := by
  simp [window]

theorem window_card (p N s : ℕ) :
    (window p N s).card = if N = 0 then p else min p (N-s) := by
  by_cases he : N = 0
  · simp [window,he]
  have h : window p N s = range (min p (N-s)) := by
    ext i
    rw [window_iff,mem_range]
    omega
  rw [h,card_range,ite_eq_right he]

theorem trim (hp : p.Prime) (h : p ∣ N) (hi : i < p) (hs : net w = s) :
    Alive p N w i ↔ Alive p 0 w i ∧ i ∈ window p N s := by
  by_cases hn : N = 0
  · simp [window_iff,hi,hn]
  rw [cross hp h (hi.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)),window_iff]
  apply and_congr_right
  intro a
  have := live_target hp a
  omega

theorem trim_gain (hp : p.Prime) (h : p ∣ N) (hi : i ∈ window p N s) (hs : net w = s) :
    Nat.ModEq p (gain N w i) (gain 0 w i) := by
  have e := trim hp h (window_iff.mp hi).1 hs
  by_cases ha : Alive p N w i
  · rw [live_gain hp ha]
  have hb : ¬Alive p 0 w i := fun b => ha (e.mpr ⟨b,hi⟩)
  rw [Alive,not_not] at ha hb
  exact show gain N w i % p = gain 0 w i % p by
    rw [Nat.mod_eq_zero_of_dvd ha,Nat.mod_eq_zero_of_dvd hb]

variable (K : Type) [Field K] [CharP K p]

theorem window_test (hp : p.Prime) (h : p ∣ N) (hw : net w = s) (hv : net v = s) :
    image K N p w = image K N p v ↔
      ∀ i ∈ window p N s, Nat.ModEq p (gain 0 w i) (gain 0 v i) := by
  rw [word_tests K p N hp.pos h]
  constructor
  · intro e i hi
    exact ((trim_gain hp h hi hw).symm.trans (e i (window_iff.mp hi).1).1).trans
      (trim_gain hp h hi hv)
  intro e i hi
  by_cases hj : i ∈ window p N s
  · have g := (trim_gain hp h hj hw).trans ((e i hj).trans (trim_gain hp h hj hv).symm)
    refine ⟨g,fun ha => ?_⟩
    have hb : Alive p N v i := by
      unfold Alive at *
      rw [Nat.dvd_iff_mod_eq_zero,← show gain N w i % p = gain N v i % p from g,
        ← Nat.dvd_iff_mod_eq_zero]
      exact ha
    have h1 := live_target hp ha
    have h2 := live_target hp hb
    omega
  exact agree_dead (fun a => hj ((trim hp h hi hw).mp a).2)
    (fun a => hj ((trim hp h hi hv).mp a).2)

end WeylWalk
