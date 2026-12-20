import Kernel

namespace Complementary

/-- Homogeneous linear recurrence with constant coefficients, allowed to start late. -/
def Recurrent (K : Type*) [Ring K] (u : ℕ → ℕ) : Prop :=
  ∃ (d N : ℕ) (c : Fin d → K), ∀ n : ℕ, N ≤ n →
    (u (n+d) : K) = ∑ i : Fin d, c i * (u (n+i.val) : K)

def gaps (r : ℕ → ℕ) (i : ℕ) := r (i+1) - r i

variable {K : Type*} [Ring K] {u : ℕ → ℕ}

theorem gap_rec (hr : StrictMono u) (h : Recurrent K u) : Recurrent K (gaps u) := by
  obtain ⟨d,N,c,eq⟩ := h
  refine ⟨d,N,c,fun n hn => ?_⟩
  have step (i : ℕ) : (gaps u (n+i) : K) = (u (n+1+i) : K) - u (n+i) := by
    rw [gaps,Nat.cast_sub (hr (Nat.lt_succ_self _)).le,show (n+i).succ=n+1+i by omega]
  simp only [step,mul_sub,Finset.sum_sub_distrib]
  rw [eq (n+1) (by omega),eq n hn]

theorem finite_repeat {L : Type} [Finite L] (F : ℕ → L) : ∃ i j, i < j ∧ F i = F j := by
  have ni : ¬Function.Injective F := fun e => Infinite.not_finite (Finite.of_injective F e)
  obtain ⟨i,j,h,ne⟩ := Function.not_injective_iff.mp ni
  rcases ne.lt_or_gt with g|g
  · exact ⟨i,j,g,h⟩
  exact ⟨j,i,g,h.symm⟩

theorem recurrent_bounded [CharZero K] (h : Recurrent K u) {C : ℕ} (hu : ∀ i, u i ≤ C) :
    ∃ i j, i < j ∧ ∀ t, u (i+t) = u (j+t) := by
  obtain ⟨d,N,c,eq⟩ := h
  let F (n : ℕ) (i : Fin d) : Fin (C+1) := ⟨u (N+n+i),Nat.lt_succ_of_le (hu _)⟩
  obtain ⟨i,j,lt,p⟩ := finite_repeat F
  refine ⟨N+i,N+j,by omega,?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < d
    · exact congrArg Fin.val (congrFun p (⟨t,ht⟩ : Fin d))
    apply Nat.cast_injective (R:=K)
    rw [show N+i+t=N+i+(t-d)+d by omega,show N+j+t=N+j+(t-d)+d by omega,
      eq _ (by omega),eq _ (by omega)]
    apply Finset.sum_congr rfl
    intro l _
    have hl := l.isLt
    rw [Nat.add_assoc (N+i),Nat.add_assoc (N+j),ih _ (by omega)]

theorem affine_tail (hr : StrictMono u) {i j : ℕ} (lt : i < j)
    (eq : ∀ t, gaps u (i+t) = gaps u (j+t)) :
    ∃ p, 0 < p ∧ ∀ t, u (j+t) = u (i+t) + p := by
  have e := hr lt
  refine ⟨u j-u i,by omega,?_⟩
  intro t
  induction t with
  | zero => simp only [Nat.add_zero]; omega
  | succ t ih =>
    have w := eq t
    unfold gaps at w
    have hi := hr (Nat.lt_succ_self (i+t))
    have hj := hr (Nat.lt_succ_self (j+t))
    rw [Nat.succ_eq_add_one] at hi hj
    rw [← Nat.add_assoc,← Nat.add_assoc i]
    omega

variable {a b r : ℕ → ℕ}

theorem period_of_shift (p : Pair a b) (q : Indices a r)
    {i j d : ℕ} (h : ∀ t, r (j+t) = r (i+t)+d) :
    ∀ n : ℕ, r i ≤ n → bit (n+d) = bit n := by
  intro n hn
  apply Bool.eq_iff_iff.mpr
  rw [← marks p q,← marks p q]
  constructor
  · rintro ⟨k,hk⟩
    have w := h 0
    simp only [Nat.add_zero] at w
    have v : j ≤ k := q.increasing.le_iff_le.mp (by omega)
    have u := h (k-j)
    rw [Nat.add_sub_of_le v] at u
    exact ⟨i+(k-j),by omega⟩
  rintro ⟨k,rfl⟩
  have v := q.increasing.le_iff_le.mp hn
  have u := h (k-i)
  rw [Nat.add_sub_of_le v] at u
  exact ⟨j+(k-i),u⟩

theorem not_recurrent (K : Type*) [Ring K] [CharZero K] (p : Pair a b) (q : Indices a r) :
    ¬ Recurrent K r := by
  intro h
  obtain ⟨i,j,lt,eq⟩ := recurrent_bounded (gap_rec q.increasing h) (gap_le p q)
  obtain ⟨d,hd,w⟩ := affine_tail q.increasing lt eq
  exact no_tail_period hd (period_of_shift p q w)

end Complementary
