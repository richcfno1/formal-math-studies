import Fabric

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype V] (G : Fabric I V) {Q : Quota I}
variable {d : Demand V} {f : Flow V}

def tone (a u : V) : ℝ :=
  if G.group u = G.group a then (if G.shore u = G.shore a then 1 else -1) else 0

theorem duality (h : Routes G Q d f) (a b : V) (z : V → ℝ) :
    (∑ u, ∑ v, (z u-z v)*f a b u v) = d a b * (z a-z b) := by
  simp only [sub_mul, sum_sub_distrib]
  rw [sum_comm (f := fun u v => z v*f a b u v),← sum_sub_distrib]
  simp only [← mul_sum,← mul_sub,← sum_sub_distrib,h.balance]
  simp only [delta,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  simp
  ring

theorem separation (hd : Admissible G d) (h : Routes G Q d f) (a b : V) :
    (∑ u, ∑ v, (tone G a u-tone G a v)*f a b u v) = 2*d a b := by
  rw [duality G h]
  by_cases hz : d a b = 0
  · simp [hz]
  have h0 := hd.2.1 _ _ hz
  simp [tone,h0.1.symm,h0.2.symm]
  ring

theorem local_bound (h : Routes G Q d f) (a b u v : V) :
    (tone G a u-tone G a v)*f a b u v ≤
      (if G.group u = G.group a ∧ G.group v ≠ G.group a then f a b u v else 0) +
      (if G.group v = G.group a ∧ G.group u ≠ G.group a then f a b u v else 0) := by
  by_cases eq : G.group u = G.group v
  · by_cases e : G.shore u = G.shore v
    · simp [tone,eq,e]
    · simp [h.avoids _ _ ⟨eq,e⟩]
  have hp := h.positive a b u v
  by_cases h1 : G.group u = G.group a
  · have h2 : G.group v ≠ G.group a := fun e => eq (h1.trans e.symm)
    by_cases hs : G.shore u = G.shore a <;> simp [tone,h1,h2,hs]
    linarith
  by_cases h2 : G.group v = G.group a
  · by_cases hs : G.shore v = G.shore a <;> simp [tone,h1,h2,hs]
    linarith
  simp [tone,h1,h2]

theorem escape (hd : Admissible G d) (h : Routes G Q d f) (a b : V) :
    2*d a b ≤ ∑ u ∈ sites G (G.group a), ∑ v,
      if G.group v = G.group a then 0 else f a b u v + f a b v u := by
  rw [← separation G hd h]
  apply le_trans (sum_le_sum (fun u _ => sum_le_sum (fun v _ => local_bound G h a b u v)))
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun u v =>
    if G.group v = G.group a ∧ G.group u ≠ G.group a then f a b u v else 0)]
  rw [← sum_add_distrib,sites,sum_filter]
  apply sum_le_sum
  intro u _
  by_cases hu : G.group u = G.group a
  · rw [← sum_add_distrib,ite_eq_left hu]
    apply sum_le_sum
    intro v _
    by_cases hv : G.group v = G.group a <;> simp [hu,hv]
  · simp [hu]


theorem demand_sum (hd : Admissible G d) (i : I) :
    target G i = ∑ a ∈ sites G i, ∑ b, 2*d a b := by
  have e : target G i = ∑ a ∈ sites G i, ∑ b, (d a b + d b a) := by
    rw [target,mass,sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [hd.2.2,(mem_sites G i a).mp ha,mul_comm]
  have ea (a : V) (ha : a ∈ sites G i) :
      (∑ b, d a b) = ∑ b ∈ sites G i, d a b := by
    symm
    apply sum_subset (subset_univ _)
    intro b _ hb
    by_contra ne
    exact hb ((mem_sites _ _ _).mpr ((hd.2.1 a b ne).1.symm.trans ((mem_sites G i a).mp ha)))
  have eb (a : V) (ha : a ∈ sites G i) :
      (∑ b, d b a) = ∑ b ∈ sites G i, d b a := by
    symm
    apply sum_subset (subset_univ _)
    intro b _ hb
    by_contra ne
    exact hb ((mem_sites _ _ _).mpr ((hd.2.1 b a ne).1.trans ((mem_sites G i a).mp ha)))
  rw [e]
  simp only [two_mul,sum_add_distrib]
  rw [sum_congr rfl ea,sum_congr rfl eb,sum_comm (f := fun a b => d b a)]

end Relay
