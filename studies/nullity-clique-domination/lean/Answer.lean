import Bipartite
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Nullity

open SimpleGraph Family
open scoped Classical

theorem family {q : ℕ} (h : 2 ≤ q) :
    (graph q).Connected ∧ Fintype.card (V q)=6*q ∧ eta (graph q)=3*q ∧
    (graph q).cliqueNum=2*q ∧ gamma (graph q)=2*q :=
  ⟨connected (by omega),order _,nullity h,clique _,domination _⟩

theorem unbounded (n : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (G : SimpleGraph U), G.Connected ∧
      Fintype.card U+n < eta G+G.cliqueNum+gamma G := by
  let q := n+3
  obtain ⟨a,b,c,d,e⟩ := family (q:=q) (by omega)
  refine ⟨V q,inferInstance,graph q,a,?_⟩
  rw [b,c,d,e]
  omega

theorem counterexample : ¬ Conjectured := by
  intro p
  obtain ⟨h,r,f,c,d⟩ := family (q:=3) (by decide)
  have z := p _ _ h
  rw [r,f,c,d] at z
  omega

def Works (a b : ℝ) :=
  ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.Connected → 2 ≤ Fintype.card U →
    (eta G:ℝ)+G.cliqueNum+a*gamma G ≤ (Fintype.card U:ℝ)+b

theorem slope {a b : ℝ} (h : Works a b) : a ≤ 1/2 := by
  by_contra! e
  have p : 0 < 2*a-1 := by linarith
  obtain ⟨s,t⟩ := exists_nat_gt (b/(2*a-1))
  let q := s+2
  have d : 2 ≤ q := by omega
  have u : b < (q:ℝ)*(2*a-1) := by
    rw [← div_lt_iff₀ p]
    exact t.trans_le (by exact_mod_cast (show s ≤ q by omega))
  have w := h _ _ (connected (q:=q) (by omega)) (by rw [order]; omega)
  rw [nullity d,clique,domination,order] at w
  push_cast at w
  nlinarith

theorem intercept {a b : ℝ} (h : Works a b) : 2*a ≤ b := by
  have w := h _ _ (connected (q:=1) le_rfl) (by rw [order]; decide)
  rw [shortNull,clique,domination,order] at w
  push_cast at w
  linarith

theorem sharp (a b : ℝ) (p : 0 ≤ a) : Works a b ↔ a ≤ 1/2 ∧ 2*a ≤ b := by
  refine ⟨fun h => ⟨slope h,intercept h⟩,?_⟩
  rintro ⟨l,r⟩ U _ G c n
  have t := allConnected c n
  have f : 2*(eta G:ℝ)+2*G.cliqueNum+gamma G ≤ 2*(Fintype.card U:ℝ)+2 := by
    exact_mod_cast t
  by_cases z : 2 ≤ gamma G
  · have q : (2:ℝ) ≤ gamma G := by exact_mod_cast z
    nlinarith
  obtain ⟨S,s,e⟩ := best G
  obtain ⟨x⟩ := c.nonempty
  have m : S.Nonempty := by
    rcases s x with h|⟨y,u,_⟩
    · exact ⟨x,h⟩
    exact ⟨y,u⟩
  have d := Finset.card_pos.mpr m
  have k : (eta G:ℝ)+G.cliqueNum ≤ Fintype.card U := by
    exact_mod_cast (show eta G+G.cliqueNum ≤ Fintype.card U by omega)
  rw [show gamma G=1 by omega]
  push_cast
  linarith

end Nullity
