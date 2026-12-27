import Presented

/-!
# Domains of nonzero columns in the double quotient

The highest and lowest positions reached by the unrestricted integer walk
determine exactly which starting positions survive the scan.
-/
namespace WeylWalk
open Step

def delta : Step → ℤ
  | U => 1
  | D => -1

def net : Word → ℤ
  | [] => 0
  | s :: w => delta s + net w

def dip : Word → ℤ
  | [] => 0
  | s :: w => max 0 (dip w - delta s)

def rise : Word → ℤ
  | [] => 0
  | s :: w => max 0 (rise w + delta s)

theorem extrema (w : Word) :
    0 ≤ dip w ∧ 0 ≤ rise w ∧ -dip w ≤ net w ∧ net w ≤ rise w := by
  induction w with
  | nil => simp [dip,rise,net]
  | cons s w ih => simp only [dip,rise,net]; omega

theorem net_append (w v : Word) : net (w ++ v) = net w + net v := by
  induction w with
  | nil => simp [net]
  | cons s w ih => rw [List.cons_append,net,net,ih,add_assoc]

theorem dip_append (w v : Word) : dip (w ++ v) = max (dip w) (dip v - net w) := by
  induction w with
  | nil => simpa [net,dip] using (max_eq_right (extrema v).1).symm
  | cons s w ih => rw [List.cons_append,dip,dip,net,ih]; omega

theorem rise_append (w v : Word) : rise (w ++ v) = max (rise w) (net w + rise v) := by
  induction w with
  | nil => simpa [net,rise] using (max_eq_right (extrema v).2.1).symm
  | cons s w ih => rw [List.cons_append,rise,rise,net,ih]; omega

variable {p N i : ℕ} {w : Word}

theorem live_target (hp : p.Prime) (h : Alive p N w i) :
    (target w i : ℤ) = i + net w := by
  induction w generalizing i with
  | nil => simp [target,net]
  | cons s w ih =>
    obtain ⟨hw,ha⟩ := (alive_cons hp).mp h
    rw [target,ih ha,net]
    cases s with
    | U => simp only [next,delta]; omega
    | D =>
      have hn : i ≠ 0 := by intro he; simp [weight,he] at hw
      simp only [next,delta]; omega

theorem live_up (hp : p.Prime) (hi : i < p) :
    Alive p p (U :: w) i ↔ i+1 < p ∧ Alive p p w (i+1) := by
  rw [alive_cons hp,next,weight]
  rcases (show i+1 ≤ p by omega).eq_or_lt with he|he
  · simp [he]
  · have h := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) he
    simp [h,he,hp.not_dvd_one]

theorem live_down (hp : p.Prime) (hi : i < p) :
    Alive p p (D :: w) i ↔ 0 < i ∧ Alive p p w (i-1) := by
  rw [alive_cons hp,next,weight]
  rcases Nat.eq_zero_or_pos i with h|h
  · simp [h]
  simp [h,Nat.not_dvd_of_pos_of_lt h hi]

theorem corridor (hp : p.Prime) (hi : i < p) (w : Word) :
    Alive p p w i ↔ dip w ≤ i ∧ (i : ℤ) + rise w < p := by
  induction w generalizing i with
  | nil => simp [Alive,gain,hp.not_dvd_one,dip,rise,hi]
  | cons s w ih =>
    have e := extrema w
    cases s with
    | U =>
      rw [live_up hp hi,dip,rise,delta]
      by_cases h : i+1 < p
      · rw [ih h]; omega
      constructor
      · rintro ⟨ha,_⟩; exact (h ha).elim
      · intro hb; omega
    | D =>
      rw [live_down hp hi,dip,rise,delta,ih (by omega)]
      omega

def Active (p : ℕ) (w : Word) : Prop := ∃ i < p, Alive p p w i

theorem active_iff (hp : p.Prime) :
    Active p w ↔ dip w + rise w < p := by
  have e := extrema w
  constructor
  · rintro ⟨i,hi,a⟩
    rw [corridor hp hi] at a
    omega
  intro h
  refine ⟨(dip w).toNat,by omega,(corridor hp (by omega) _).mpr ?_⟩
  omega

theorem same_support (hp : p.Prime) {v : Word}
    (he : Tests p p w v) (ha : Active p w) :
    dip w = dip v ∧ rise w = rise v ∧ net w = net v := by
  obtain ⟨i,hi,hw⟩ := ha
  have hv := (agree_live (he i hi)).mp hw
  have hg : net w = net v := by
    have h := (he i hi).2 hw
    have h1 := live_target hp hw
    have h2 := live_target hp hv
    omega
  have h1 := (corridor hp hi _).mp hw
  have h2 := (corridor hp hi _).mp hv
  have hw' := extrema w
  have hv' := extrema v
  have h (i : ℕ) (hi : i < p) :
      (dip w ≤ i ∧ (i : ℤ) + rise w < p) ↔ (dip v ≤ i ∧ (i : ℤ) + rise v < p) := by
    rw [←corridor hp hi,←corridor hp hi]
    exact agree_live (he i hi)
  have a := h (dip w).toNat (by omega)
  have b := h (dip v).toNat (by omega)
  have c := h ((p : ℤ)-1-rise w).toNat (by omega)
  have d := h ((p : ℤ)-1-rise v).toNat (by omega)
  exact ⟨by omega,by omega,hg⟩

/-- A nonzero image remembers both extremes and the total displacement. -/
theorem visible {K : Type} [Field K] [CharP K p] (hp : p.Prime) {v : Word}
    (he : image K p p w = image K p p v) (ha : Active p w) :
    dip w = dip v ∧ rise w = rise v ∧ net w = net v :=
  same_support hp ((word_tests K p p hp.pos (dvd_refl _) w v).mp he) ha

end WeylWalk
