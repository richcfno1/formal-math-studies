import Repetition.Definitions
import Circular.Threshold
import Intermediate.BinaryLower
import Intermediate.Threshold

/-!
Integer inequalities for periodic readings are transported to actual
finite lists. The lower bounds below do not use any upper construction.
-/
namespace Repetition

private theorem forced {a b r p : ℕ} (hp : 0 < p) (hb : 0 < b) (h : a*p ≤ b*r) :
    (a : ℝ)/b ≤ (r : ℝ)/p := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hp),
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, Nat.mul_comm r]
  exact h

theorem endpoint_length_iff {n a b : ℕ} (hn : 0 < n) (hb : 0 < b) (m : ℕ) :
    CircleLength n m (PlusFree ((a : ℝ)/b)) ↔ _root_.Intermediate.AtLength n a b m := by
  rw [circle_length_iff hn (plus_mono _) m]
  unfold _root_.Intermediate.AtLength
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  simp only [PlusFree]
  constructor
  · intro h i r p le hp pr eq
    have v := h i r p le hp pr eq
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hb),
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, Nat.mul_comm r] at v
    exact v
  · intro h i r p le hp pr eq
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hb),
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, Nat.mul_comm r]
    exact h i r p le hp pr eq

theorem relax {n m : ℕ} {x β : ℝ} (lt : x < β)
    (h : CircleLength n m (PlusFree x)) : CircleLength n m (Strict β) := by
  obtain ⟨w,len,ok⟩ := h
  exact ⟨w,len,fun z rot y fac ne p least => lt_of_le_of_lt (ok z rot y fac ne p least) lt⟩

theorem cut_circle {n m : ℕ} {T : Test} (h : CircleLength n m T) :
    LinearLength n m T := by
  obtain ⟨w,len,ok⟩ := h
  exact ⟨w,len,ok w ⟨[],w,by simp⟩⟩

theorem ordinary_ratio (n : ℕ) (hn : 2 ≤ n) :
    ordinaryValue n = (Threshold.num n : ℝ) / Threshold.den n := by
  by_cases two : n = 2
  · subst n; norm_num [ordinaryValue,Threshold.num,Threshold.den]
  by_cases three : n = 3
  · subst n; norm_num [ordinaryValue,Threshold.num,Threshold.den]
  by_cases four : n = 4
  · subst n; norm_num [ordinaryValue,Threshold.num,Threshold.den]
  simp [ordinaryValue,Threshold.num,Threshold.den,two,three,four,
    Nat.cast_sub (show 1 ≤ n by omega)]

/-- The finite obstruction applies to a single sufficiently long linear word. -/
theorem linear_obstruction {n m : ℕ} {β : ℝ} (hn : 2 ≤ n)
    (hm : Threshold.limit n ≤ m) (ok : LinearLength n m (Strict β)) :
    ordinaryValue n < β := by
  obtain ⟨f,free⟩ := (linear_length_iff (by omega : 0 < n) (strict_mono β) m).mp ok
  obtain ⟨i,r,p,fit,hp,pr,rep,bad⟩ := Threshold.lower n hn f
  have hb : 0 < Threshold.den n := by
    unfold Threshold.den
    split <;> first | omega | split <;> first | omega | split <;> omega
  rw [ordinary_ratio n hn]
  exact lt_of_le_of_lt (forced hp hb bad) (free i r p (by omega) hp pr rep)

/-- For two letters the linear lower bound is insufficient.
Use an odd circle above the proposed cutoff. -/
theorem binary_obstruction {β : ℝ} (ok : Intermediate 2 (Strict β)) :
    (7 : ℝ)/3 < β := by
  obtain ⟨N,ok⟩ := ok
  obtain ⟨m,hm,bad⟩ := _root_.Intermediate.Binary.lower (N+1)
  obtain ⟨f,per,safe⟩ := (circle_length_iff (by decide : 0 < 2)
    (strict_mono β) m).mp (ok m hm)
  obtain ⟨i,r,p,fit,hp,pr,rep,bound⟩ := bad f per
  have lt := lt_of_le_of_lt (forced hp (by decide : 0 < 3) bound)
    (safe i r p fit hp pr rep)
  simpa using lt

theorem necessary {n : ℕ} {β : ℝ} (hn : 2 ≤ n) (ok : Intermediate n (Strict β)) :
    intermediateValue n < β := by
  by_cases two : n = 2
  · subst n
    simpa [intermediateValue] using binary_obstruction ok
  rw [intermediateValue,ite_eq_right two]
  obtain ⟨N,h⟩ := ok
  exact linear_obstruction hn (m := N + Threshold.limit n + 1) (by omega)
    (cut_circle (h _ (by omega)))

end Repetition
