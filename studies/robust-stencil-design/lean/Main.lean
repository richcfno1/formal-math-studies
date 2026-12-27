import Ends

/-! # Robust one-sided stencil design with recalibration -/

noncomputable section
namespace Stencil

variable {I : Type*} [LinearOrder I] [Fintype I] {q L : ℝ} {h a : I} {k n : ℕ}

theorem unique_nominal (hq : RangeOK q) (hL : 0 < L) (hk : k < Fintype.card I)
    (hh : ∀ i, h ≤ i) (hn : (Design q L h).Nonempty) :
    ∃! x, Optimal k q L h x := by
  obtain ⟨x,hx⟩ := optimum_exists hq hL hk hn
  exact ⟨x,hx,fun _ hy => rigid hq hL hh hk hy hx⟩

theorem minimax [Nontrivial I] (hq : RangeOK q) (hL : 0 < L)
    (hk : k < Fintype.card I) (hh : ∀ i, h ≤ i) (ha : ∀ i, i ≤ a) (hne : h ≠ a)
    (hn : (Design q L h).Nonempty) :
    ∃ x ∈ Design q L h, x a = 1 ∧
      (∀ m ∈ Jitter q, Bounds k (realize x m) (estimate k (realize x m)) (worst k q x)) ∧
      ∀ y ∈ Design q L h, ∀ (A : Nodes I → Nodes I → ℝ) R,
        (∀ m ∈ Jitter q, Bounds k (realize y m) (A m) R) →
        ∀ j, worst k q x + penalty q L (x j) (y j) ≤ R := by
  obtain ⟨x,hx⟩ := optimum_exists hq hL hk hn
  refine ⟨x,hx.1,full_span hq hL hx hk hne ha,?_,?_⟩
  · intro m hm P hp y hy
    exact (achieve (physical hq hL hx.1 hm) hk _ hp y hy).trans
      (all_realizations hq hL hx.1 hk hm)
  intro y hy A R hA j
  exact (growth hq hL hh hk hx hy j).trans
    ((robust_radius hq hL hy hk R).mp ⟨A,hA⟩)

theorem dimension_threshold (hq : RangeOK q) (hL : 0 < L) (hn : 0 < n)
    (hk : k ≤ n) :
    (∃! x, Optimal k q L (0 : Fin (n+1)) x) ↔ L < q^n := by
  constructor
  · rintro ⟨x,hx,_⟩
    exact feasible_only hq hn hx.1
  intro h
  exact unique_nominal hq hL (by simpa using Nat.lt_succ_of_le hk)
    (fun i => Fin.zero_le i) ((feasible_iff hq hL hn).mpr h)

theorem adversary [Nontrivial I] (hq : RangeOK q) (hL : 0 < L)
    (hk : k < Fintype.card I) (hh : ∀ i, h ≤ i) (ha : ∀ i, i ≤ a)
    {x m : Nodes I} (hx : x ∈ Design q L h) (hm : m ∈ Jitter q)
    (he : cost k (realize x m) = worst k q x) :
    m h = 1 ∧ m a = q ∧ ∀ i, m i = q ∨ m i = 1 := by
  have ht := endpoints hq hL hx hk hm he.ge hh ha
  exact ⟨ht.1,ht.2,extremal_endpoint hq hL hx hk hm
    (fun _ hz => (all_realizations hq hL hx hk hz).trans_eq he.symm)⟩

theorem two_node (hq : RangeOK q) (hL : 0 < L) (hl : L < q) :
    ∃ x : Nodes (Fin 2), Optimal 1 q L 0 x ∧ worst 1 q x = 2/(q-L) := by
  obtain ⟨x,hx,_⟩ := (dimension_threshold (n := 1) (k := 1) hq hL (by decide) le_rfl).mpr
    (by simpa using hl)
  have hk : 1 < Fintype.card (Fin 2) := by simp
  have ha : ∀ i : Fin 2, i ≤ 1 := by decide
  have hy := full_span hq hL hx hk (by decide : (0 : Fin 2) ≠ 1) ha
  obtain ⟨e,he⟩ := choose_corner 1 q x
  obtain ⟨h₁,h₂,_⟩ := adversary hq hL hk (fun i => Fin.zero_le i) ha hx.1
    (corner_mem hq e) he.symm
  refine ⟨x,hx,?_⟩
  have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  have ht : ({0,1} : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he]
  simp [ht,cost,row,term,choices,den,others,hu,gap,realize,h₁,h₂,hx.1.1,hy,
    abs_of_neg (sub_neg.mpr hl),abs_of_pos (sub_pos.mpr hl)]
  ring

end Stencil
