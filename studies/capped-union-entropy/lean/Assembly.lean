import Tensor
import Limit

/-! # Combining a family that preserves entropy with one that suppresses overlaps -/

namespace Capped
open Finset

variable {I W J : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W]
    {A : Finset J → Family I} {B : Finset J → Family W}
    {N M : ℕ}

def mix (A : Finset J → Family I) (B : Finset J → Family W) (t k : ℕ)
    (T : Finset J) := tensor (power t (A T)) (power k (B T))

theorem mix_single (ha : System A N) (hb : System B M) (t k : ℕ) (j : J) :
    (mix A B t k {j}).card = N^t * M^k := by
  rw [mix,tensor_card,power_card,power_card,ha.single,hb.single]

omit [Fintype J] [Fintype I] in
theorem mix_disjoint (A : Finset J → Family I) (hd : Suppresses B M) (t k : ℕ)
    (hk : 0 < k) (j l : J) (hne : j ≠ l) :
    Disjoint (mix A B t k {j}) (mix A B t k {l}) := by
  rw [disjoint_left]
  intro z hz hw
  have hu := (mem_box _ _).mp ((mem_tensor _ _ _).mp hz).2 (⟨0,hk⟩ : Fin k)
  have hv := (mem_box _ _).mp ((mem_tensor _ _ _).mp hw).2 (⟨0,hk⟩ : Fin k)
  exact disjoint_left.mp (hd.separate _ _ hne) hu hv

theorem System.powers (ha : System A N) (t : ℕ) (T V : Finset J)
    (x) (hx : x ∈ power t (A T)) (y) (hy : y ∈ power t (A V)) :
    x ∪ y ∈ power t (A (T ∪ V)) := by
  apply (mem_box _ _).mpr
  intro k
  rw [part_union]
  exact ha.closed _ _ _ ((mem_box _ _).mp hx k) _ ((mem_box _ _).mp hy k)

theorem mix_closed (ha : System A N) (hb : System B M) (t k : ℕ)
    (T V : Finset J) (x) (hx : x ∈ mix A B t k T) (y) (hy : y ∈ mix A B t k V) :
    x ∪ y ∈ mix A B t k (T ∪ V) := by
  obtain ⟨⟨a,b⟩,hx₁,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨c,d⟩,hy₁,rfl⟩ := mem_image.mp hy
  obtain ⟨ha',hb'⟩ := mem_product.mp hx₁
  obtain ⟨hc',hd'⟩ := mem_product.mp hy₁
  exact mem_image.mpr ⟨(a ∪ c,b ∪ d), mem_product.mpr
    ⟨ha.powers t T V a ha' c hc',hb.powers k T V b hb' d hd'⟩,
    (split_union _ _ _ _).symm⟩

omit [Fintype J] in
theorem Preserves.powers (ha : Preserves A N) (t : ℕ) (j l : J) (hne : j ≠ l)
    (z : Finset (Fin t × I)) :
    (((power t (A {j})) ×ˢ (power t (A {l}))).filter fun p => p.1 ∪ p.2 = z).card ≤ N^t := by
  refine le_trans (box_fiber _ _ z) ?_
  have hh := prod_le_prod (s := (univ : Finset (Fin t)))
    (fun p _ => ha j l hne (part z p))
  simpa using hh

theorem mix_fiber (hp : Preserves A N) (hb : System B M) (t k : ℕ) (j l : J)
    (hne : j ≠ l) (z : Finset ((Fin t × I) ⊕ (Fin k × W))) :
    (((mix A B t k {j}) ×ˢ (mix A B t k {l})).filter fun p => p.1 ∪ p.2 = z).card *
      N^t ≤ (N^t * M^k) * (N^t * M^k) := by
  have hh := tensor_fiber (power t (A {j})) (power t (A {l}))
    (power k (B {j})) (power k (B {l})) z
  rw [power_card,power_card,hb.single,hb.single] at hh
  refine le_trans (Nat.mul_le_mul_right _ (hh.trans (Nat.mul_le_mul_right _
    (hp.powers t j l hne _)))) ?_
  exact le_of_eq (by ring)

theorem low_arith {r a d E D Z c : ℕ}
    (hc : 0 < c) (he : 2*E*(D*c) < Z)
    (hd : 2*d < r*D) (ha : a*D = d*Z) :
    2*(a+E) < r*Z := by
  have h₁ := Nat.mul_le_mul_right Z (show 2*d+1 ≤ r*D from hd)
  have h₂ : 2*E*D < Z := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ hc)) he
  apply Nat.lt_of_mul_lt_mul_right (a := D)
  linarith only [h₁,h₂,ha]

theorem mix_low (ha : System A N) (hb : System B M) (t k E : ℕ)
    (he : 2*E*(N*M) < N^t*M^k) (p : (Fin t × I) ⊕ (Fin k × W)) :
    2*((∑ j : J, deg (mix A B t k {j}) p) + E) < Fintype.card J * (N^t*M^k) := by
  rcases p with p | p
  · refine low_arith hb.pos he (ha.low p.2) ?_
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mix,tensor_left,power_card,hb.single,mul_right_comm]
    have hh := power_deg t (A {j}) p
    rw [ha.single] at hh
    rw [hh,mul_assoc]
  · rw [mul_comm N M] at he
    refine low_arith ha.pos he (hb.low p.2) ?_
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mix,tensor_right,power_card,ha.single,mul_assoc]
    have hh := power_deg k (B {j}) p
    rw [hb.single] at hh
    rw [hh,mul_left_comm]

end Capped
