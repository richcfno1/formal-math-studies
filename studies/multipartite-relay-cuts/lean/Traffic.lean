import Rigidity

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V]
variable {G : Fabric I V} {Q : Quota I} {d : Demand V} {f : Flow V}
variable {i j : I} {u v a b : V} {U : Finset I}

def visits (G : Fabric I V) (f : Flow V) (i j : I) (u v : V) :=
  (∑ a ∈ sites G i, incident f a u v) + ∑ a ∈ sites G j, incident f a v u

theorem paid_out (hd : Admissible G d) (hf : Routes G Q d f)
    (ht : need (target G) U = Cut (budget G Q) U) (hi : i ∈ U) (hne : i ≠ j)
    (hu : u ∈ sites G i) (hv : v ∈ sites G j) : load f u v = visits G f i j u v := by
  have he := (saturated (charge_shares G hd hf) ht i j (.inl hi)).1
  have e : total G f i j ≤ ∑ x ∈ sites G i, ∑ y ∈ sites G j, visits G f i j x y := by
    apply (total_le G hf hne).trans
    rw [← he,spent_eq G hne,spent_eq G hne.symm]
    rw [sum_comm (s := sites G j) (t := sites G i)]
    simp only [visits,sum_add_distrib,le_refl]
  symm
  exact matrix_eq (fun x _ y _ => charge G hf hne x y) e u hu v hv

theorem no_transit (hd : Admissible G d) (hf : Routes G Q d f)
    (ht : need (target G) U = Cut (budget G Q) U) (hu : G.group u ∈ U)
    (hne : G.group u ≠ G.group v) (ha : G.group a ≠ G.group u)
    (hb : G.group a ≠ G.group v) : f a b u v = 0 ∧ f a b v u = 0 := by
  let A := sites G (G.group u)
  let B := sites G (G.group v)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro t ht hs
    exact hne (((mem_sites _ _ _).mp ht).symm.trans ((mem_sites _ _ _).mp hs))
  have hn : a ∉ A ∪ B := by simp [A,B,mem_sites,ha,hb]
  have hp (k : V) : 0 ≤ incident f k u v :=
    sum_nonneg fun _ _ => add_nonneg (hf.positive _ _ _ _) (hf.positive _ _ _ _)
  have he := paid_out hd hf ht hu hne ((mem_sites G _ u).mpr rfl) ((mem_sites G _ v).mpr rfl)
  have sym (k : V) : incident f k v u = incident f k u v := by
    unfold incident
    apply sum_congr rfl
    intro _
    exact fun _ => add_comm _ _
  change load f u v = (∑ k ∈ A, incident f k u v) + ∑ k ∈ B, incident f k v u at he
  simp_rw [sym] at he
  rw [← sum_union dis] at he
  have h : (∑ k ∈ insert a (A ∪ B), incident f k u v) ≤ load f u v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hp k)
  rw [sum_insert hn,← he] at h
  have e : f a b u v + f a b v u ≤ incident f a u v :=
    single_le_sum (f := fun t => f a t u v + f a t v u)
      (fun _ _ => add_nonneg (hf.positive _ _ _ _) (hf.positive _ _ _ _)) (mem_univ b)
  constructor <;> linarith [hf.positive a b u v,hf.positive a b v u]

theorem no_outsider (hd : Admissible G d) (hf : Routes G Q d f)
    (ht : need (target G) U = Cut (budget G Q) U) (hu : G.group u ∈ U)
    (hn : G.group a ∉ U) (hne : G.group u ≠ G.group v) :
    f a b u v = 0 ∧ f a b v u = 0 := by
  have ha : G.group a ≠ G.group u := fun e => hn (e.symm ▸ hu)
  by_cases hb : G.group a = G.group v
  · have hv : G.group v ∉ U := by rwa [← hb]
    have he := (tight_links hd hf ht hu hne).2 hv
    rw [spent_eq G hne.symm] at he
    have bound : f a b v u + f a b u v ≤
        (∑ x ∈ sites G (G.group v), ∑ y ∈ sites G (G.group u),
          ∑ k ∈ sites G (G.group v), incident f k x y) := by
      have hp (k x y : V) : 0 ≤ incident f k x y :=
        sum_nonneg fun _ _ => add_nonneg (hf.positive _ _ _ _) (hf.positive _ _ _ _)
      apply le_trans _ (single_le_sum
        (f := fun x => ∑ y ∈ sites G (G.group u), ∑ k ∈ sites G (G.group v), incident f k x y)
        (fun x _ => sum_nonneg fun y _ => sum_nonneg fun k _ => hp k x y)
        ((mem_sites G _ v).mpr rfl))
      apply le_trans _ (single_le_sum
        (f := fun y => ∑ k ∈ sites G (G.group v), incident f k v y)
        (fun y _ => sum_nonneg fun k _ => hp k v y) ((mem_sites G _ u).mpr rfl))
      apply le_trans _ (single_le_sum (f := fun k => incident f k v u)
        (fun k _ => hp k v u) ((mem_sites G _ a).mpr hb))
      exact single_le_sum (f := fun t => f a t v u + f a t u v)
        (fun _ _ => add_nonneg (hf.positive _ _ _ _) (hf.positive _ _ _ _)) (mem_univ b)
    rw [he] at bound
    constructor <;> linarith [hf.positive a b u v,hf.positive a b v u]
  exact no_transit hd hf ht hu hne ha hb

end Relay
