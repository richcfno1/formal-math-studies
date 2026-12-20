import Critical

namespace SQ

/-- k equal consecutive blocks, with equality as finite lists. -/
def Copies (w : Word) (i p k : ℕ) :=
  0 < p ∧ ∀ j, j < k → factor w (i+j*p) p = factor w i p

theorem copies_period {w : Word} {i p k : ℕ} :
    Copies w i p k ↔ Period (factor w i (k*p)) p := by
  rw [period_iff]
  apply and_congr_right
  intro hp
  constructor
  · intro h j hj
    have e := Nat.mod_add_div j p
    have f : j/p+1 < k := by
      by_contra! bad
      have u := Nat.mul_le_mul_right p bad
      rw [Nat.add_mul,one_mul,Nat.mul_comm (j/p)] at u
      omega
    have y := (h _ (by omega : j/p < k)).trans (h (j/p+1) f).symm
    have u : j%p < p := Nat.mod_lt j hp
    have g := congrArg (fun l : List Bool => l[j%p]?) y
    rw [List.getElem?_eq_getElem (by simp [u]),List.getElem?_eq_getElem (by simp [u])] at g
    simp only [factor,List.getElem_ofFn,Option.some.injEq,Nat.add_mul,one_mul,
      Nat.mul_comm (j/p)] at g
    rwa [show i+(p*(j/p))+j%p=i+j by omega,
      show i+(p*(j/p)+p)+j%p=i+j+p by omega] at g
  · intro h j hj
    induction j with
    | zero => simp
    | succ j ih =>
      apply Eq.trans _ (ih (by omega))
      apply List.ext_getElem (by simp)
      intro a _ ha
      simp only [factor_len] at ha
      have m := Nat.mul_le_mul_right p hj
      rw [Nat.succ_mul,Nat.succ_mul] at m
      have f := h (j*p+a) (by omega)
      simp only [factor,List.getElem_ofFn,Nat.succ_mul]
      rw [show i+(j*p+p)+a=i+(j*p+a)+p by omega,show i+j*p+a=i+(j*p+a) by omega]
      exact f.symm

theorem integer_max :
    (∃ i p, Copies X i p 5) ∧ ∀ i p k, Copies X i p k → k ≤ 5 := by
  refine ⟨⟨18,3,copies_period.mpr five_example⟩,fun i p k h => ?_⟩
  exact Nat.le_of_mul_le_mul_right (max_excess (copies_period.mp h)) h.1

def xSquares : List ℕ := [1,2,3,4,5,6,7,9,12,15,18,21,27]
def tSquares : List ℕ := [1,2,3,4,5,6,7,9]

theorem square_classification (p : ℕ) :
    ((∃ i, Copies X i p 2) ↔ p ∈ xSquares) ∧ ((∃ i, Copies t i p 2) ↔ p ∈ tSquares) := by
  by_cases e : 0 < p
  · simp only [copies_period,period_iff,e,true_and,show 2*p-p=p by omega]
    rw [x_spectrum e le_rfl,t_spectrum e le_rfl]
    constructor
    · unfold XBound xSquares
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · unfold TBound tSquares
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  · have l : p = 0 := by omega
    simp [Copies,l,xSquares,tSquares]

theorem high_powers (p k : ℕ) (hk : 3 ≤ k) :
    (∃ i, Copies X i p k) ↔ (p = 2 ∧ k ≤ 4) ∨ (p = 3 ∧ k ≤ 5) := by
  by_cases e : 0 < p
  · have hr := Nat.mul_le_mul_right p hk
    simp only [copies_period]
    rw [period_table e (by omega : 2*p ≤ k*p)]
    unfold XBound
    constructor
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|
         ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> omega
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> norm_num <;> omega
  · have l : p = 0 := by omega
    simp [Copies,l]

end SQ
