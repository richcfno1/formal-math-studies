import Monotonicity

/-! Independent finite-trajectory expression. Each list contains all visited
vertices after the starting point, in their actual temporal order. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
variable {G : Graph V}

def paths (V : Type) [Fintype V] : ℕ → Finset (List V)
  | 0 => {[]}
  | t+1 => (univ ×ˢ paths V t).image (fun p => p.1 :: p.2)

def prob (G : Graph V) : V → List V → ℝ
  | _, [] => 1
  | x, z::l => if z ∈ G.N x then prob G z l / deg G x else 0

def stopped (y : V) : V → List V → ℕ
  | x, [] => if x=y then 0 else 1
  | x, z::l => if x=y then 0 else stopped y z l + 1

def mean (G : Graph V) (x y : V) (t : ℕ) : ℝ :=
  ∑ l ∈ paths V t, prob G x l * stopped y x l

theorem all_paths (t : ℕ) (l : List V) : l ∈ paths V t ↔ l.length=t := by
  induction t generalizing l with
  | zero => simp [paths]
  | succ t ih =>
    cases l with
    | nil => simp [paths]
    | cons a l =>
      simp [paths,ih]

theorem paths_sum (t : ℕ) (f : List V → ℝ) :
    (∑ l ∈ paths V (t+1), f l) = ∑ z, ∑ l ∈ paths V t, f (z::l) := by
  rw [paths,sum_image,sum_product]
  rintro ⟨a,u⟩ _ ⟨b,v⟩ _ eq
  simpa using eq

omit [Fintype V] in
theorem prob_nn (G : Graph V) (x : V) (l : List V) : 0 ≤ prob G x l := by
  induction l generalizing x with
  | nil => simp [prob]
  | cons z l ih =>
    rw [prob]; split
    · exact div_nonneg (ih z) (by unfold deg;positivity)
    · exact le_rfl

theorem weighted (G : Graph V) (x : V) (t : ℕ) (f : List V → ℝ) :
    (∑ l ∈ paths V (t+1), prob G x l * f l) =
      (∑ z ∈ G.N x, ∑ l ∈ paths V t, prob G z l * f (z::l)) / deg G x := by
  rw [paths_sum,on_set (G.N x),div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ G.N x
  · simp only [prob,h,↓reduceIte,sum_mul]
    exact sum_congr rfl fun l _ => by ring
  · simp [prob,h]

theorem total_prob (c : Connected G) (size : 2 ≤ Fintype.card V) (x : V) (t : ℕ) :
    (∑ l ∈ paths V t, prob G x l) = 1 := by
  induction t generalizing x with
  | zero => simp [paths,prob]
  | succ t ih =>
    obtain ⟨y,_,ne⟩ := exists_mem_ne (show 1 < #(univ : Finset V) by rw [card_univ];omega) x
    have u := weighted G x t (fun _ => 1)
    have p := (deg_pos c ne.symm).ne'
    unfold deg at p
    simpa [ih,deg,p] using u

theorem finite_mean (c : Connected G) (size : 2 ≤ Fintype.card V) (x y : V) (t : ℕ) :
    mean G x y t = trunc G x y (t+1) := by
  induction t generalizing x with
  | zero => by_cases e : x=y <;> simp [mean,paths,prob,stopped,trunc,survive,e]
  | succ t ih =>
    by_cases ne : x=y
    · subst x
      rw [trunc_self,mean]
      exact sum_eq_zero fun l _ => by cases l <;> simp [stopped]
    rw [mean,weighted,trunc_step ne]
    have eq (z : V) : (∑ l ∈ paths V t, prob G z l * stopped y x (z::l)) =
        trunc G z y (t+1) + 1 := by
      rw [← ih,mean]
      simp [stopped,ne,mul_add,sum_add_distrib,total_prob c size]
    simp_rw [eq]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_div]
    change _ + deg G x / deg G x = _
    rw [div_self (deg_pos c ne).ne',add_comm]

theorem expectation (c : Connected G) (size : 2 ≤ Fintype.card V) (x y : V) :
    Tendsto (mean G x y) atTop (𝓝 (H G x y)) := by
  have e : mean G x y = fun t => trunc G x y (t+1) := funext (finite_mean c size x y)
  rw [e]
  exact (tendsto_add_atTop_iff_nat 1).mpr (converges c x y)

/-- End-to-end form in terms of actual finite walk probabilities. -/
theorem literal (n : ℕ) (hn : 4 ≤ n) :
    ∃ T : ℕ → Fin n → Fin n → ℝ,
      (∀ d, 2 ≤ d → d<n → ∀ x y, Tendsto (mean (broom n d) x y) atTop (𝓝 (T d x y))) ∧
      ∀ d e, 2 ≤ d → d<e → e<n →
        (∑ x : Fin n, ∑ y ∈ univ.filter (fun y => x.val < y.val), max (T d x y) (T d y x)) <
        (∑ x : Fin n, ∑ y ∈ univ.filter (fun y => x.val < y.val), max (T e x y) (T e y x)) := by
  refine ⟨fun d => H (broom n d),?_,?_⟩
  · intro d a g x y
    exact expectation (broom_connected a g) (by rw [Fintype.card_fin];omega) x y
  · intro d e a w q
    exact conjecture n hn d e a w (by omega)

end
end Broom
