import Compare

namespace Randic

open Finset
noncomputable section

variable {E : Graph} {k n r m : ℕ}

theorem incidence (h : Has k m E) : (∑ v ∈ vertices E, deg E v) = m * k := by
  simp_rw [deg,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ E, k := by
      apply sum_congr rfl
      intro e a
      have j : (vertices E).filter (· ∈ e) = e := by
        ext v
        exact mem_filter.trans ⟨And.right,fun hv => ⟨inside a hv,hv⟩⟩
      rw [← card_filter,j,h.2 e a]
    _ = _ := by simp [h.1]

theorem enough (w : Window k n r) (h : Has k (count k n r) E) :
    n+1 ≤ (vertices E).card := by
  by_contra a
  exact w.between.1.not_ge ((upper h).trans (Nat.choose_le_choose k (by omega)))

theorem budget (w : Window k n r) (h : Has k (count k n r) E)
    {x y : ℕ} (a : x ∈ vertices E) (b : ∀ v ∈ vertices E, deg E y ≤ deg E v) :
    deg E x + n * deg E y ≤ n * D k n + r*k := by
  have j : n ≤ ((vertices E).erase x).card := by
    have := enough w h
    rw [card_erase_of_mem a]
    omega
  have s := sum_le_sum (s:=(vertices E).erase x) (f:=fun _ => deg E y) (g:=deg E)
    (fun v q => b v (mem_of_mem_erase q))
  rw [sum_const,smul_eq_mul] at s
  have t := (Nat.mul_le_mul_right (deg E y) j).trans s
  have z := Nat.add_le_add_right t (deg E x)
  rw [sum_erase_add _ _ a, incidence h,count,add_mul,←w.identity,add_comm] at z
  exact z

theorem strongSpread (w : Window k n r) (h : Maximum k (count k n r) E) :
    ∃ x ∈ vertices E, ∃ y ∈ vertices E,
      D k n ≤ deg E x ∧ n * deg E y + D k n ≤ n * deg E x + r*k := by
  obtain ⟨x,a,t⟩ := forces w h
  obtain ⟨y,b,c⟩ := exists_min_image (vertices E) (deg E) ⟨x,a⟩
  have g := budget w h.1 a c
  have j := Nat.mul_le_mul_left n t
  exact ⟨x,a,y,b,t,by omega⟩

theorem arithmetic (w : Window k n r) {x y : ℕ}
    (h : n*y + D k n ≤ n*x + r*k) : n + 2*y ≤ 2*x + 3 := by
  have t := w.quad
  have u := w.width
  have e := w.order
  have f : (n-1)*(n-2) + 3*n = n*n+2 := by
    have g : n-1 + 1 = n := by omega
    have j : n-2 + 2 = n := by omega
    nlinarith
  have z : n * (n+2*y) < n * (2*x+4) := by nlinarith
  have l := Nat.lt_of_mul_lt_mul_left z
  omega

theorem spread (w : Window k n r) (h : Maximum k (count k n r) E) :
    ∃ x ∈ vertices E, ∃ y ∈ vertices E, n + 2 * deg E y ≤ 2 * deg E x + 3 := by
  obtain ⟨x,a,y,b,_,g⟩ := strongSpread w h
  exact ⟨x,a,y,b,arithmetic w g⟩

theorem irregular (w : Window k n r) (h : Maximum k (count k n r) E) :
    ¬ Balanced (vertices E) E := by
  obtain ⟨x,a,y,b,t⟩ := spread w h
  intro g
  have := g x a y b
  have := w.order
  omega

end
end Randic
