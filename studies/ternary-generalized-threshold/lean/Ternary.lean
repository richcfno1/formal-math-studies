import Ternary.Collision
import Ternary.Powers

namespace Ternary

/-- A finite prefix obstruction with a quantitative improvement
    over the proposed exponent. Both comparisons are strict. -/
theorem journal {l : Nat} (hl : 10000000 ≤ l) (w : Word) :
    ∃ x p n : Nat, l ≤ p ∧ x+n ≤ 27000*l ∧ Repetition w x p n ∧
      (denominator l+1)*p < denominator l*n ∧ (l+1)*p < l*n := by
  obtain ⟨x,p,r,hp,hr,hn,he,hm⟩ := collision hl w
  have hd : denominator l ≤ l := Nat.sub_le _ _
  have hle := Nat.mul_le_mul_right r hd
  refine ⟨x,p,p+r,hp,by omega,asRepetition (by omega) hr hm,?_,?_⟩
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

/-- No infinite word even at the larger exponent. -/
theorem stronger {l : Nat} (hl : 10000000 ≤ l) :
    ¬ ∃ w, FreePlus w l (denominator l+1) (denominator l) := by
  rintro ⟨w,hw⟩
  obtain ⟨x,p,n,hp,_,rep,he,_⟩ := journal hl w
  exact Nat.not_le_of_lt he (hw x p n hp rep)

/-- The proposed value fails for every l ≥ 10⁷. -/
theorem failure {l : Nat} (hl : 10000000 ≤ l) :
    ¬ ThresholdAt l (l+1) l := by
  intro h
  obtain ⟨w,hw⟩ := necessary h
  obtain ⟨x,p,n,hp,_,rep,_,he⟩ := journal hl w
  exact Nat.not_le_of_lt he (hw x p n hp rep)

/-- Ilie–Ochem–Shallit, TCS 2005, Conjecture 2. -/
def Conjecture2 := ∀ l : Nat, 2 ≤ l → ThresholdAt l (l+1) l

theorem refutation : ¬ Conjecture2 :=
  fun h => failure (l:=10000000) (by decide) (h _ (by decide))

end Ternary
