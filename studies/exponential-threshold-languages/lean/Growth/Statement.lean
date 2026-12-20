import Growth.FiniteWords

/-! Literal finite-list language. Only Std and the independent definitions
of factors and least periods from project 06 are needed in this file. -/
namespace Growth
open Original

def endpoint (n r p : Nat) := (n-1)*r ≤ n*p

def ThresholdWord (n N : Nat) (w : Word n) : Prop :=
  w.length = N ∧ LinearFree (endpoint n) w

/-- A quantitative, every-length exponential lower bound with integral scale D. -/
def Exponential (n : Nat) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∀ N : Nat,
    ∃ f : Fin (2^(N/D)) → Word n,
      (∀ i, ThresholdWord n N (f i)) ∧ ∀ i j, f i = f j → i = j

/-- P. Ochem, A generator of morphisms for infinite words,
RAIRO-ITA 40 (2006), Conjecture 4.4. -/
def Ochem := ∀ n : Nat, 5 ≤ n → Exponential n

abbrev Input := Nat → Bool

def Scheme (n D : Nat) : Prop :=
  ∀ N b : Nat, D*b ≤ N → ∃ f : Input → Nat → Fin n,
    (∀ z i r p, i+r ≤ N → 0 < p → p ≤ r →
      (∀ j, j+p < r → f z (i+j) = f z (i+p+j)) → endpoint n r p) ∧
    ∀ z w, (∀ i, i < N → f z i = f w i) → ∀ j, j < b → z j = w j

theorem mono (n : Nat) : AcceptsLargerPeriod (endpoint n) :=
  fun _ _ _ _ h ok => Nat.le_trans ok (Nat.mul_le_mul_left _ h)

theorem exponential {n D : Nat} (pos : 0 < D) (code : Scheme n D) : Exponential n := by
  refine ⟨D,pos,?_⟩
  intro N
  obtain ⟨f,good,back⟩ := code N (N/D) (Nat.mul_div_le _ _)
  refine ⟨fun z => seg (f z.val.testBit) 0 N,?_,?_⟩
  · intro z
    refine ⟨seg_len _ _ _,(linear_word_iff (mono n) _ _ _).mpr ?_⟩
    intro i r h
    rw [Nat.zero_add]
    exact fun p => good z.val.testBit i r p h
  · intro z w eq
    have same (i : Nat) (lt : i < N) : f z.val.testBit i = f w.val.testBit i := by
      have hh := congrArg (fun L : Word n => L[i]?) eq
      change (seg (f z.val.testBit) 0 N)[i]? = (seg (f w.val.testBit) 0 N)[i]? at hh
      rw [List.getElem?_eq_getElem (by simp [lt]), List.getElem?_eq_getElem (by simp [lt])] at hh
      simpa only [seg,List.getElem_ofFn,Nat.zero_add,Option.some.injEq] using hh
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i < N/D
    · exact back _ _ same i lt
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt lt)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z.isLt le),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt le)]

end Growth
