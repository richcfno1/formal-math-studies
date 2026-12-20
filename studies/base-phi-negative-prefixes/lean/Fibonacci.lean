import Lucas

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


/-- True is letter a, false is letter b. -/
def F (n : ℕ) := decide (beat (n+1)-beat n=2)
def G : ℕ → Bool | 0 => false | n+1 => F n
def H : ℕ → Bool | 0 => true | n+1 => F n

/-- Start of the n-th block after applying a ↦ ab and b ↦ a. -/
def block (f : ℕ→Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => block f n + if f n then 2 else 1

def Fixed (f : ℕ→Bool) := ∀ n, f (block f n)=true ∧
  (f n=true → f (block f n+1)=false)

theorem beat_bounds (n : ℕ) : (beat n:ℝ)<(n+1:ℝ)*φ ∧ (n+1:ℝ)*φ < (beat n:ℝ)+1 := by
  have hl := frac_strict (show (n:ℤ)+1≠0 by omega)
  have hu := (frac_bounds ((n:ℤ)+1)).2
  unfold atPhi at hl hu
  unfold beat
  push_cast at *
  constructor <;> linarith

theorem beat_next (n : ℕ) : beat (n+1)-beat n=if F n then 2 else 1 := by
  obtain ⟨hl,hu⟩ := beat_bounds n
  obtain ⟨ha,hb⟩ := beat_bounds (n+1)
  push_cast at ha hb
  have h1 : 0<beat (n+1)-beat n := by
    have : (0:ℝ)<(beat (n+1):ℝ)-(beat n:ℝ) := by linarith [one_lt_goldenRatio]
    exact_mod_cast this
  have h2 : beat (n+1)-beat n<3 := by
    have : (beat (n+1):ℝ)-(beat n:ℝ)<3 := by linarith [goldenRatio_lt_two]
    exact_mod_cast this
  simp [F];split <;> omega

theorem block_eq (n : ℕ) : (block F n:ℤ)+1=beat n := by
  induction n with
  | zero => rw [block,beat_zero];simp
  | succ n ih =>
    rw [block]
    have hn := beat_next n
    push_cast
    split_ifs at * <;> omega

theorem block_bounds (n : ℕ) :
    (beat n:ℝ)+n<(beat n:ℝ)*φ ∧ (beat n:ℝ)*φ<(beat n:ℝ)+n+1 ∧
    (beat n:ℝ)+n+2<((beat n:ℝ)+1)*φ ∧ ((beat n:ℝ)+1)*φ<(beat n:ℝ)+n+3 := by
  obtain ⟨hl,hu⟩ := beat_bounds n
  have hp : 0<φ-1 := sub_pos.mpr one_lt_goldenRatio
  have ha := mul_lt_mul_of_pos_right hl hp
  have hb := mul_lt_mul_of_pos_right hu hp
  have he : ((n:ℝ)+1)*φ*(φ-1)=(n:ℝ)+1 := by linear_combination (n+1:ℝ)*goldenRatio_sq
  exact ⟨by linarith [goldenRatio_lt_two],by linarith,by linarith,
    by linarith [goldenRatio_lt_two]⟩

theorem start_block (n : ℕ) : beat (block F n)=beat n+n ∧
    beat (block F n+1)=beat n+n+2 := by
  obtain ⟨ha,hb,hc,hd⟩ := block_bounds n
  constructor
  · rw [beat,block_eq]
    exact Int.floor_eq_iff.mpr (by push_cast; exact ⟨ha.le,hb⟩)
  rw [beat,Nat.cast_succ,block_eq]
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

theorem fibonacci_fixed : Fixed F := by
  intro n
  obtain ⟨ha,hb⟩ := start_block n
  constructor
  · simp [F,hb,ha]
  intro h
  have hc := (start_block (n+1)).1
  rw [block,h,ite_eq_left rfl] at hc
  have hd := beat_next n
  rw [h,ite_eq_left rfl] at hd
  change beat (block F n+1+1)=_ at hc
  simp [F,hb]
  omega


theorem block_large {f : ℕ→Bool} (h : Fixed f) (n : ℕ) (hn : 0<n) : n<block f n := by
  have h0 : f 0=true := (h 0).1
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [block,h0]
    | succ n =>
      specialize ih (Nat.zero_lt_succ _)
      rw [block]
      split <;> omega

theorem locate (f : ℕ→Bool) (m : ℕ) :
    ∃ n, m=block f n ∨ (m=block f n+1 ∧ f n=true) := by
  induction m with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨n,rfl|⟨rfl,h⟩⟩ := ih
    · cases h : f n
      · exact ⟨n+1,Or.inl (by simp [block,h])⟩
      exact ⟨n,Or.inr ⟨rfl,h⟩⟩
    exact ⟨n+1,Or.inl (by simp [block,h])⟩

theorem fibonacci_unique {f : ℕ→Bool} (h : Fixed f) : f=F := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m=0
    · rw [hm];exact (h 0).1.trans (fibonacci_fixed 0).1.symm
    obtain ⟨n,hb⟩ := locate f m
    have hn : n<m := by
      by_cases e : n=0
      · omega
      have := block_large h n (by omega)
      omega
    have he (j : ℕ) (hj : j≤n) : block f j=block F j := by
      induction j with
      | zero => rfl
      | succ j his => rw [block,block,ih j (by omega),his (by omega)]
    rcases hb with hb|⟨hb,ha⟩
    · rw [hb,(h n).1,he _ le_rfl,(fibonacci_fixed n).1]
    rw [hb,(h n).2 ha,he _ le_rfl,(fibonacci_fixed n).2 (by rw [← ih n hn,ha])]

end Phi
