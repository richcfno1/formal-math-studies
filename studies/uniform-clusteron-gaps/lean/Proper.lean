import Denominators

open Finset
namespace Clusteron
noncomputable section

variable {y : ℤ} {S : ℤ → Prop} {a b : K}

theorem tiny_zero : Tiny y S 0 := by
  refine ⟨0,1,Den.one,?_,by simp⟩
  rw [Polynomial.degree_zero,Polynomial.degree_one]
  exact WithBot.bot_lt_coe 0

theorem tiny_recip (k : ℤ) (hk : S k) : Tiny y S ((lin (y+k))⁻¹) := by
  refine ⟨1,factor (y+k),Den.lin k hk,?_,?_⟩
  · rw [Polynomial.degree_one,factor,Polynomial.degree_X_add_C]
    exact WithBot.coe_lt_coe.mpr (show 0 < (1:ℕ) by decide)
  · rw [map_one,one_div,lin]

theorem tiny_add (ha : Tiny y S a) (hb : Tiny y S b) : Tiny y S (a+b) := by
  obtain ⟨p,d,hd,hpd,rfl⟩ := ha
  obtain ⟨q,e,he,hqe,rfl⟩ := hb
  refine ⟨p*e+d*q,d*e,hd.mul he,?_,?_⟩
  · apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    simp only [Polynomial.degree_mul]
    exact max_lt (WithBot.add_lt_add_right (Polynomial.degree_eq_bot.not.mpr (den_ne he)) hpd)
      (WithBot.add_lt_add_left (Polynomial.degree_eq_bot.not.mpr (den_ne hd)) hqe)
  · rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ (embed_ne (den_ne hd))
      (embed_ne (den_ne he))]

theorem tiny_mul (ha : Tiny y S a) (hb : Tiny y S b) : Tiny y S (a*b) := by
  obtain ⟨p,d,hd,hpd,rfl⟩ := ha
  obtain ⟨q,e,he,hqe,rfl⟩ := hb
  refine ⟨p*q,d*e,hd.mul he,?_,?_⟩
  · rw [Polynomial.degree_mul,Polynomial.degree_mul]
    exact lt_of_le_of_lt (add_le_add_right hqe.le _)
      (WithBot.add_lt_add_right (Polynomial.degree_eq_bot.not.mpr (den_ne he)) hpd)
  · rw [map_mul,map_mul,div_mul_div_comm]

theorem tiny_scale (c : ℚ) (ha : Tiny y S a) : Tiny y S (scalar c * a) := by
  obtain ⟨p,d,hd,hpd,rfl⟩ := ha
  refine ⟨Polynomial.C c * p,d,hd,?_,?_⟩
  · rw [Polynomial.degree_mul]
    apply lt_of_le_of_lt _ hpd
    simpa using add_le_add_left (Polynomial.degree_C_le (a := c)) p.degree
  · rw [map_mul,embed_C,mul_div_assoc]

theorem tiny_neg (ha : Tiny y S a) : Tiny y S (-a) := by
  simpa using tiny_scale (-1) ha

theorem tiny_finset {ι : Type} (s : Finset ι) (f : ι → K)
    (H : ∀ i ∈ s, Tiny y S (f i)) : Tiny y S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tiny_zero (y := y) (S := S))
  | insert a s h ih =>
    rw [sum_insert h]
    exact tiny_add (H _ (mem_insert_self _ _)) (ih fun i hi => H _ (mem_insert_of_mem hi))

end
end Clusteron
