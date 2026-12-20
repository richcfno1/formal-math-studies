import Asymptotic

namespace SQ
noncomputable section

def factor (w : Word) (i r : ℕ) := List.ofFn (fun j : Fin r => w (i+j.val))

def Period (x : List Bool) (p : ℕ) :=
  0 < p ∧ x.take (x.length-p) = x.drop p

def LeastPeriod (x : List Bool) (p : ℕ) := Period x p ∧ ∀ q, Period x q → p ≤ q

def exponents (w : Word) : Set ℝ :=
  {b | ∃ i r p, 0 < r ∧ LeastPeriod (factor w i r) p ∧ b=(r:ℝ)/(p:ℝ)}

def critical (w : Word) := sSup (exponents w)

@[simp] theorem factor_len (w : Word) (i r : ℕ) : (factor w i r).length = r := by
  simp [factor]

theorem least_exists (x : List Bool) (hx : 0 < x.length) : ∃ p, LeastPeriod x p := by
  have h : Period x x.length := ⟨hx,by simp⟩
  suffices ∀ n, Period x n → ∃ p, LeastPeriod x p from this _ h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases l : ∃ p, p < n ∧ Period x p
    · obtain ⟨p,u,v⟩ := l
      exact ih _ u v
    · exact ⟨n,hn,fun p hp => Nat.le_of_not_lt (fun g => l ⟨p,g,hp⟩)⟩

theorem period_iff {w : Word} {i r p : ℕ} :
    Period (factor w i r) p ↔ 0 < p ∧ Agree w i p (r-p) := by
  unfold Period
  rw [factor_len]
  apply and_congr_right
  intro _
  constructor
  · intro e j hj
    have h : ((factor w i r).take (r-p)).length > j := by simp; omega
    have g : ((factor w i r).drop p).length > j := by simp; omega
    have q := congrArg (fun l : List Bool => l[j]?) e
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem g,
      List.getElem_take,List.getElem_drop] at q
    simpa only [factor,List.getElem_ofFn,Option.some.injEq,Nat.add_assoc,
      Nat.add_comm p j] using q
  · intro e
    apply List.ext_getElem (by simp)
    intro j _ hj
    rw [List.getElem_take,List.getElem_drop]
    simp only [List.length_drop,factor_len] at hj
    simpa only [factor,List.getElem_ofFn,Nat.add_assoc,Nat.add_comm p j] using e j hj

theorem period_table {r p : ℕ} (hp : 0 < p) (hr : 2*p ≤ r) :
    (∃ i, Period (factor X i r) p) ↔ XBound p (r-p) := by
  rw [← x_spectrum hp (by omega)]
  simp only [period_iff,hp,true_and]

theorem max_excess {i r p : ℕ} (a : Period (factor X i r) p) : r ≤ 5*p := by
  obtain ⟨hp,h⟩ := period_iff.mp a
  by_cases l : p ≤ r-p
  · have t := x_bound h hp l
    unfold XBound at t
    omega
  · omega

theorem five_example : Period (factor X 18 15) 3 := by
  exact period_iff.mpr ⟨by decide,witness (by decide +kernel)⟩

theorem largest : IsGreatest (exponents X) 5 := by
  constructor
  · refine ⟨18,15,3,by decide,⟨five_example,?_⟩,by norm_num⟩
    intro q h
    have := max_excess h
    omega
  · rintro b ⟨i,r,p,_,e,rfl⟩
    have u : (0:ℝ) < p := by exact_mod_cast e.1.1
    rw [div_le_iff₀ u]
    exact_mod_cast max_excess e.1

theorem shallit : critical X = 5 := largest.csSup_eq

theorem fifth_period {i p : ℕ} (h : Period (factor X i (5*p)) p) : p = 3 := by
  have g := (period_table h.1 (by omega : 2*p ≤ 5*p)).mp ⟨i,h⟩
  unfold XBound at g
  omega

theorem period_limit (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i r p, N ≤ r → LeastPeriod (factor X i r) p →
      1 ≤ (r:ℝ)/p ∧ (r:ℝ)/p < 1+ε := by
  obtain ⟨N,h⟩ := arbitrarily_small_excess ε he
  refine ⟨5*N+1,fun i r p hr a => ?_⟩
  have hp : p ≤ r := a.2 r ⟨by omega,by simp⟩
  have m := max_excess a.1
  have p0 : (0:ℝ) < p := by exact_mod_cast a.1.1
  constructor
  · exact (le_div_iff₀ p0).mpr (by rw [one_mul]; exact_mod_cast hp)
  · have f := h p (by omega) i _ (period_iff.mp a.1).2
    rw [Nat.cast_sub hp,sub_add_cancel] at f
    exact f

def Original (w : Word) : Prop :=
  ∀ (n : ℕ) (ds : List Digit), value ds = n → w n = decide (total ds % 2 = 1)

theorem conjecture : (∃ w, Original w) ∧
    ∀ w, Original w → IsGreatest (exponents w) 5 ∧ critical w = 5 := by
  refine ⟨⟨X,original⟩,fun w hw => ?_⟩
  have eq : w=X := funext (fun i => hw i (digits i) (digits_correct i))
  exact eq.symm ▸ (show IsGreatest (exponents X) 5 ∧ critical X = 5 from ⟨largest,shallit⟩)

end
end SQ
