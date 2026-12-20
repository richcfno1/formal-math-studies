import Pairs
namespace Minimum
def Many (R : Type) : Prop := ∀ i : R, ∃ j l : R, i≠j ∧ i≠l ∧ j≠l

theorem many_of_card {R : Type} [Fintype R] [DecidableEq R] (h : 3 ≤ Fintype.card R) :
    Many R := by
  have aux (i j : R) : ∃ q : R, i≠q ∧ j≠q := by
    by_contra hn
    have f : Finset.univ ⊆ ({i,j} : Finset R) := by
      intro q _
      simp
      by_contra g
      exact hn ⟨q,fun e => g (.inl e.symm),fun e => g (.inr e.symm)⟩
    have t := (Finset.card_le_card f).trans Finset.card_le_two
    rw [Finset.card_univ] at t
    omega
  intro i
  obtain ⟨j,hj,_⟩ := aux i i
  obtain ⟨q,hq,hjq⟩ := aux i j
  exact ⟨j,q,hj,hq,hjq⟩

namespace Sheet
variable {R : Type} [DecidableEq R] (S : Sheet R) {i j : R}

theorem bp (h : Many R) (i : R) : 0 < S.b i := by
  by_contra hn
  obtain ⟨j,l,ij,il,jl⟩ := h i
  have e : S.b i=0 := by omega
  exact jl (S.flat_unique (S.flat_max (S.zero_forces e ij)) (S.flat_max (S.zero_forces e il)))

theorem unique_y (h : Many R) (ne : i≠j) : S.y i≠S.y j :=
  S.distinct (S.bp h i) (S.bp h j) ne

theorem no_interior (h : Many R) (i : R) (t s : ℕ) (ht : t ≤ S.k)
    (lo : s*S.B < t*S.b i) (hi : t*S.b i < s*S.k) : False := by
  have g := S.limit i
  have sp : 0<s := by
    by_contra hn
    rw [show s=0 by omega,Nat.zero_mul] at hi
    omega
  have st : s<t := by
    by_contra hn
    exact (Nat.not_le_of_lt lo) (Nat.mul_le_mul (by omega) g)
  have eq (j : R) := Nat.le_antisymm (S.upper i j t s (by omega) ht sp (by omega) hi)
      (S.lower i j t s (by omega) ht sp (by omega) lo)
  have x := eq i
  simp [tick] at x
  have dt : S.k < 2*t := by
    by_contra hn
    have a := S.lower i i (2*t) (2*s) (by omega) (by omega) (by omega) (by omega)
      (by linarith only [lo])
    have b := S.upper i i (2*t) (2*s) (by omega) (by omega) (by omega) (by omega)
      (by linarith only [hi])
    simp [tick] at a b
    linarith only [a,b,x]
  have E (j : R) (ne : i≠j) : S.y j = t := by
    have z := eq j
    simp [tick,ne] at z
    have a := congrArg (· * S.y j) x
    have b := congrArg (· * S.y i) z
    have e : t * (S.M i j * S.y i) + S.y j = t * (S.M i i * S.y j) := by
      linarith only [a,b]
    have p := S.yp j
    have r := S.yk j
    exact Nat.eq_of_dvd_of_lt_two_mul (by omega)
      ((Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr
        (e.symm ▸ Nat.dvd_mul_right _ _)) (by omega)
  obtain ⟨j,l,ij,il,jl⟩ := h i
  exact S.unique_y h jl ((E j ij).trans (E l il).symm)

theorem endpoint (h : Many R) (ne : i≠j) :
    S.B*S.M i j=S.b i*S.y j ∨ S.k*S.M i j=S.b i*S.y j := by
  have a := S.other (S.bp h i) ne
  by_contra hn
  have b : S.B*S.M i j≠S.b i*S.y j := fun f => hn (.inl f)
  have c : S.k*S.M i j≠S.b i*S.y j := fun f => hn (.inr f)
  exact S.no_interior h i (S.y j) (S.M i j) (S.yk j).le
    (by rw [Nat.mul_comm,Nat.mul_comm (S.y j)]; omega)
    (by rw [Nat.mul_comm,Nat.mul_comm (S.M i j)]; omega)

theorem halve {d u v b : ℕ} (ub : u<d) (up : 0<u) (bp : 0<b)
    (eq : d*v=b*u) : ∃ w a, 0<a ∧ 2*w≤d ∧ d*a=b*w := by
  by_cases h : 2*u≤d
  · exact ⟨u,v,by
      by_contra hn
      have := Nat.mul_pos bp up
      rw [show v=0 by omega,Nat.mul_zero] at eq
      omega,h,eq⟩
  · have g := Nat.mul_lt_mul_of_pos_left ub bp
    have e : v<b := by
      by_contra hn
      have a := Nat.mul_le_mul_left d (show b≤v by omega)
      linarith
    refine ⟨d-u,b-v,by omega,by omega,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub,eq,Nat.mul_comm d b]

theorem separate (h : Many R) (i : R) {u v m n : ℕ} (hu : u<S.B) (pu : 0<u)
    (eu : S.B*m=S.b i*u) (hv : v<S.k) (pv : 0<v) (ev : S.k*n=S.b i*v) : False := by
  obtain ⟨w,a,p,h₁,e₁⟩ := halve hu pu (S.bp h i) eu
  obtain ⟨z,c,q,h₂,e₂⟩ := halve hv pv (S.bp h i) ev
  have g := S.gap
  rw [g] at e₂
  refine S.no_interior h i (w+z) (a+c) (by omega) ?_ ?_
  · linarith only [e₁,e₂,q]
  · rw [g]
    linarith only [e₁,e₂,p]

theorem nonflat_lower (h : Many R) (nf : ¬S.Flat i) (hy : S.y j<S.B) (ne : i≠j) :
    S.k*S.M i j=S.b i*S.y j := by
  rcases S.endpoint h ne with u|l
  · exfalso
    apply nf
    intro r
    by_cases ir : i=r
    · subst r
      have a := (S.bounds (S.bp h i) i).2
      simp [tick] at a
      have b := S.diagonal i
      by_contra hn
      have f : S.B*S.M i i=S.b i*S.y i+1 := by omega
      have t := congrArg (· * S.y j) f
      have q := congrArg (· * S.y i) u
      have eq : S.B * (S.M i j * S.y i) + S.y j = S.B * (S.M i i * S.y j) := by
        linarith only [t,q]
      exact (Nat.not_le_of_lt hy) (Nat.le_of_dvd (S.yp j)
        ((Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr
          (eq.symm ▸ Nat.dvd_mul_right _ _)))
    · rcases S.endpoint h ir with a|a
      · exact a
      · exact (S.separate h i hy (S.yp j) u (S.yk r) (S.yp r) a).elim
  · exact l

end Sheet
end Minimum
