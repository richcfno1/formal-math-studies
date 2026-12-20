import RatSpace

open Finset
namespace Clusteron
noncomputable section

/-- Products of monic linear factors with shifts in a specified set. -/
inductive Den (y : ℤ) (S : ℤ → Prop) : P → Prop where
  | one : Den y S 1
  | lin (k : ℤ) (h : S k) : Den y S (factor (y+k))
  | mul {p q : P} : Den y S p → Den y S q → Den y S (p*q)

theorem den_ne {y : ℤ} {S : ℤ → Prop} {d : P} (hd : Den y S d) : d ≠ 0 := by
  induction hd with
  | one => exact one_ne_zero
  | lin => exact factor_ne _
  | mul _ _ hi hj => exact mul_ne_zero hi hj

theorem factor_coprime {a b : ℤ} (h : a ≠ b) : IsCoprime (factor a) (factor b) := by
  have hn : (a:ℚ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  let p : P := Polynomial.C ((a:ℚ) - b)⁻¹
  refine ⟨p,-p,?_⟩
  rw [neg_mul,← sub_eq_add_neg,← mul_sub]
  have H : factor a - factor b = Polynomial.C ((a:ℚ)-b) := by
    rw [map_sub]
    unfold factor
    ring
  rw [H]
  unfold p
  rw [← map_mul,inv_mul_cancel₀ hn,map_one]

theorem den_coprime {y : ℤ} {p q : P}
    (hp : Den y (fun k => 0 < k) p) (hq : Den y (fun k => k < 0) q) :
    IsCoprime p q := by
  induction hp with
  | one => exact isCoprime_one_left
  | mul _ _ hi hj => exact hi.mul_left hj
  | lin k hk =>
    induction hq with
    | one => exact isCoprime_one_right
    | mul _ _ hi hj => exact hi.mul_right hj
    | lin j hj => exact factor_coprime (by omega)

/-- A proper rational function with poles restricted by a shift predicate. -/
def Tiny (y : ℤ) (S : ℤ → Prop) (x : K) : Prop :=
  ∃ p d : P, Den y S d ∧ p.degree < d.degree ∧ x = embed p / embed d

theorem separation {y : ℤ} {x : K} (hp : Tiny y (fun k => 0 < k) x)
    (hn : Tiny y (fun k => k < 0) x) : x = 0 := by
  obtain ⟨p,d,hd,hpd,hp⟩ := hp
  obtain ⟨q,e,he,_,hq⟩ := hn
  have H := (div_eq_div_iff (embed_ne (den_ne hd)) (embed_ne (den_ne he))).mp
    (hp.symm.trans hq)
  rw [← map_mul,← map_mul] at H
  have hdiv : d ∣ p := (den_coprime hd he).dvd_of_dvd_mul_right
    (by rw [embed_inj H];exact dvd_mul_left _ _)
  have : p = 0 := by
    by_contra hp'
    exact hpd.not_ge (Polynomial.degree_le_of_dvd hdiv hp')
  rw [hp,this,map_zero,zero_div]

end
end Clusteron
