import Discrete
import Tournament
import Expansion

/-! The least optimal support is identical for the two continuous models. -/
noncomputable section
namespace Layer

def Wins (t : ℝ) {I : Type} [Fintype I] (D : Digraph I) (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
  ∀ (J : Type) [Fintype J] (E : Digraph J) (v : J → ℝ),
    (∀ j, 0 ≤ v j) → (∑ j, v j) = 1 → starScore E t v ≤ starScore D t w

def Enough (t : ℝ) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (D : Digraph I) (w : I → ℝ), Fintype.card I ≤ n ∧ Wins t D w

variable {t a b : ℝ} {l : List ℝ} {n : ℕ}

theorem order_wins (ht : 0 < t) (ht' : t ≤ 1) (h : Global t l) :
    Wins t (orderGraph l.length) l.get := by
  obtain ⟨hp,hm,he⟩ := oriented_realizes t h.1
  refine ⟨fun i => (hp i).le,hm,?_⟩
  intro J _ E v hv hs
  obtain ⟨k,hk,_,hk'⟩ := oriented_reduction E t v ht ht' hv hs
  rw [he]
  exact hk'.trans (h.2 k hk)

theorem host_budget (ht : 0 < t) (ht' : t ≤ 1) (h : Minimal t l) (n : ℕ) :
    Enough t n ↔ l.length ≤ n := by
  constructor
  · rintro ⟨I,_,D,w,hs,hw⟩
    obtain ⟨k,hk,hc,hv⟩ := oriented_reduction D t w ht ht' hw.1 hw.2.1
    obtain ⟨hp,hm,he⟩ := oriented_realizes t h.global_opt.1
    by_contra! hn
    have hu := hw.2.2 _ (orderGraph l.length) l.get (fun i => (hp i).le) hm
    rw [he] at hu
    exact (h.min_length k hk ((hc.trans hs).trans_lt hn)).not_ge (hu.trans hv)
  · intro hn
    exact ⟨_,_,_,_,by simpa using hn,order_wins ht ht' h.global_opt⟩

theorem host_transition (ht : 0 < t) (ht' : t ≤ 1) :
    Enough t 2 ↔ phase t ≤ 0 := by
  obtain ⟨l,h⟩ := finite_optimum ht ht'
  rw [host_budget ht ht' h]
  constructor
  · intro h2
    have hn := needs_two ht (by omega) (budget_free h)
    match l with
    | [] | [_] => simp at hn
    | _::_::_::_ => simp at h2
    | [a,b] =>
      have hb : Best t 2 [a,b] :=
        ⟨h.global_opt.1,h2,fun k hk _ => h.global_opt.2 k hk,h.min_length⟩
      exact (two_transition ht ht' hb).mp h.global_opt
  · exact fun hp => phase_bound ht ht' hp (budget_free h)

theorem least_host_law (ht : 0 < t) (ht' : t ≤ 1/4) :
    ∃ m : ℕ, (∀ n, Enough t n ↔ m ≤ n) ∧
    |(m:ℝ) - (2 + Real.log (1/t) / Real.log (1+s))| ≤ 73 / Real.log (1+s) := by
  have h1 : t ≤ 1 := by linarith
  obtain ⟨l,hl⟩ := finite_optimum ht h1
  exact ⟨l.length,host_budget ht h1 hl,count_estimate ht ht' hl⟩

theorem density_bounds (ht : 0 < t) (ht' : t ≤ 1) (hn : 3 ≤ n) :
    ∃ l, Minimal t l ∧
      (∃ k : List ℕ, k.length = l.length ∧ k.sum = n ∧ 3*value t l ≤ density t k) ∧
      (∀ k : List ℕ, k.sum = n → density t k ≤ 3*value t l * (n:ℝ)^2 / ((n-1:ℝ)*(n-2:ℝ))) := by
  obtain ⟨l,h⟩ := finite_optimum ht ht'
  refine ⟨l,h,discrete_lower t h.global_opt.1 n hn,?_⟩
  intro k hk
  subst n
  obtain ⟨r,hr,_,hu⟩ := discrete_upper t ht.le k hn
  have hs : (3:ℝ) ≤ k.sum := by exact_mod_cast hn
  apply le_trans hu
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by linarith) (by linarith))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.global_opt.2 r hr) (by norm_num)) (sq_nonneg _)
end Layer
