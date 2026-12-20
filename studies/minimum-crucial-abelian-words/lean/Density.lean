import Profile

namespace Minimum
open Finset
theorem pay {R : Type} [DecidableEq R] [Fintype R] (s : Finset R) (c : ℕ) :
    (∑ i, if i ∈ s then c else 0) = s.card*c := by
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  exact sum_const_nat (by intros; rfl)

theorem full {n c : ℕ} : (∑ _ : Fin n, c) = n*c := by
  rw [sum_const_nat (m:=c) (by intros; rfl),card_univ,Fintype.card_fin]

namespace Profile
variable {n k : ℕ} (P : Profile n k)

def good := univ.filter (fun i => i≠P.N ∧ P.y i=k ∧ n≤2*P.p i)

theorem abundant (h : P.p P.N < k*n) (hn : 100*k*k ≤ n) : 2*(3*k*k) < P.good.card := by
  let a := univ.filter (fun i => 2*P.p i<n)
  have ca : a.card ≤ (n+1)/2 := by
    have f : a.card ≤ (range ((n+1)/2)).card := by
      apply card_le_card_of_injOn P.p _ P.inj.injOn
      intro i hi
      have g := (mem_filter.mp hi).2
      apply mem_range.mpr
      omega
    simpa using f
  have w (i : Fin n) (_ : i ∈ univ) :
      k+1 ≤ P.y i + (if i ∈ P.rare then k+1 else 0)
        + (if i ∈ ({P.N} : Finset (Fin n)) then k+1 else 0)
        + (if i ∈ a then 1 else 0) + (if i ∈ P.good then 1 else 0) := by
    simp only [P.mem,mem_singleton,a,good,mem_filter,mem_univ,true_and]
    by_cases e : i=P.N
    · simp [e]; omega
    simp only [e,ne_eq,not_false_eq_true,true_and,ite_false]
    split <;> split <;> split <;> omega
  have z := sum_le w
  rw [full,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,pay,pay,pay,pay,
    card_singleton] at z
  have t : (∑ i, P.y i) ≤ P.p P.N := P.total
  have r := Nat.mul_le_mul_right (k+1) P.few
  have s := P.size
  have v : 2*a.card ≤ n+1 := by omega
  nlinarith

/-- The middle and final elements are the two ordinary letters. -/
theorem clustered (h : P.p P.N < k*n) (hn : 100*k*k ≤ n) :
    ∃ i r, P.p i<P.p r ∧ i ∈ P.good ∧ r ∈ P.good ∧ P.M i i=k := by
  let f (i : Fin n) := 3*k*P.p i/n
  have g (i : Fin n) (_ : i ∈ P.good) : f i<3*k*k := by
    apply (Nat.div_lt_iff_lt_mul P.np).mpr
    have e := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt (P.last i) h)
      (show 0<3*k by have := P.kp; omega)
    linarith
  obtain ⟨u,i,r,a,b,hu,hi,hr,ef⟩ := triple P.inj g (P.abundant h hn)
  have w := (mem_filter.mp hu).2.2.2
  have y := (mem_filter.mp hi).2.2.1
  have t := Nat.lt_mul_div_succ (3*k*P.p r) P.np
  have d := Nat.div_mul_le_self (3*k*P.p u) n
  have e : 3*k*P.p r < n*(f u+1) := by rw [ef];exact t
  change f u*n ≤ 3*k*P.p u at d
  have sz := P.size
  have B : (k-1)+1=k := by omega
  have pr : (k-1)*P.p r ≤ k*P.p u := by
    have eq := congrArg (· * P.p r) B
    linarith
  have ne : u≠i := fun h => by subst u;omega
  have ri : r≠i := fun h => by subst r;omega
  have m := P.less ne a.le
  have l := P.mono b.le i
  have nmi : P.M i i ≤ P.y i := P.mono (P.last i) i
  have c := P.compare r u i (k-1) k (by omega) (by omega) P.kp le_rfl pr
  simp [tick,ne,ri] at c
  refine ⟨i,r,b,hi,hr,?_⟩
  have q := Nat.mul_le_mul_left (k-1) l
  have v := Nat.mul_le_mul_left k (show P.M u i+1≤P.M i i from m)
  have a' := congrArg (· * P.M i i) B
  linarith

end Profile
end Minimum
