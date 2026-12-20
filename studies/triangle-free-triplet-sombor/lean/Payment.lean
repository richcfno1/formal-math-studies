import Centers

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
variable {N : ℕ}

def budget (G : SimpleGraph V) (h : V → ℝ) := ∑ x, (G.degree x:ℝ)*h x
def bid (N : ℕ) (G : SimpleGraph V) (x : V) := g N (G.degree x)
def pay (N : ℕ) (G : SimpleGraph V) (x : V) := price N / (G.degree x:ℝ)

theorem transpose (G : SimpleGraph V) (h : V → ℝ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, h y) = budget G h := by
  have j (x : V) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  simp_rw [j,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have k (x : V) : (if G.Adj x y then h y else 0) = (if G.Adj y x then h y else 0) := by
    simp only [adj_comm (G:=G) (u:=x) (v:=y)]
  simp_rw [k]
  rw [←sum_filter,←j,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]

theorem splitSum (G : SimpleGraph V) (h : V → ℝ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, (h x+h y)) = 2 * budget G h := by
  simp_rw [sum_add_distrib]
  rw [transpose,two_mul]
  simp [budget]

theorem localCharge (d : G.Adj x y) (f : Ceiling G N) (h : 4 ≤ N) :
    bid N G x + bid N G y ≤ pay N G x + pay N G y := by
  have j := edgePrice h (incident d) (incident d.symm) (f _ _ d)
  simpa [bid,pay,charge,mul_add,div_eq_mul_inv] using j

theorem localExact (d : G.Adj x y) (f : Ceiling G N) (h : 4 ≤ N) :
    bid N G x + bid N G y = pay N G x + pay N G y ↔ Split N (G.degree x) (G.degree y) := by
  constructor
  · intro j
    apply equality h (incident d) (incident d.symm) (f _ _ d)
    simpa [bid,pay,charge,mul_add,div_eq_mul_inv] using j
  intro s
  simpa [bid,pay,charge,mul_add,div_eq_mul_inv] using exactPrice h s

theorem settle (f : Ceiling G N) (h : 4 ≤ N) :
    budget G (bid N G) ≤ budget G (pay N G) ∧
    (budget G (bid N G) = budget G (pay N G) ↔ Tight G N) := by
  have u (x : V) : ∀ y ∈ G.neighborFinset x, bid N G x + bid N G y ≤ pay N G x + pay N G y :=
    fun _ t => localCharge ((mem_neighborFinset _ _ _).mp t) f h
  have b : ∀ x ∈ (univ : Finset V),
      (∑ y ∈ G.neighborFinset x, (bid N G x+bid N G y)) ≤
      ∑ y ∈ G.neighborFinset x, (pay N G x+pay N G y) := fun x _ => sum_le_sum (u x)
  have a := sum_le_sum b
  have j := sum_eq_sum_iff_of_le b
  rw [splitSum,splitSum] at a j
  refine ⟨by linarith,?_,?_⟩
  · intro p x y d
    have t := j.mp (by rw [p]) x (mem_univ _)
    exact (localExact d f h).mp ((sum_eq_sum_iff_of_le (u x)).mp t y
      ((mem_neighborFinset _ _ _).mpr d))
  intro s
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  apply j.mpr
  intro x _
  apply sum_congr rfl
  intro y hy
  have d := (mem_neighborFinset _ _ _).mp hy
  exact (localExact d f h).mpr (s x y d)

end
end Triple
