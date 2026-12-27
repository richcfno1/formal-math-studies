import Levels

/-! In the final window of d+1 sites an alternating contact can have
at most one rank change. This prevents missing strict winners. -/
noncomputable section
open Polynomial Lagrange Finset
namespace Exterior

variable {d : ℕ} {x y : Fin d → ℝ} {z A B : ℝ} {h : ℝ → ℝ} {D : Finset ℝ}

def Window (D : Finset ℝ) (s : ℕ) (x : Fin d → ℝ) :=
  ∀ i, i.val + s ≤ rankOf D (x i) ∧ rankOf D (x i) ≤ i.val + s + 1

theorem adjacent_forbidden (hx : Optimal D h A z x) (hy : Optimal D h A z y)
    (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 < h a) (ha : 0 ≤ A)
    {i j : Fin d} (he : j.val = i.val + 1) : x j ≠ y i := by
  intro hn
  have heq := contact_node h A hx.1.1 j
  rw [hn,unique_contact hx hz (fun a h => (hh a h).le) ha hy hz,
    contact_node h A hy.1.1,alt he,neg_mul] at heq
  have hp := mul_ne_zero (show signs j ≠ 0 by simp [signs]) (hh _ (hy.1.2 i)).ne'
  exact hp (by linarith)

theorem window_jump (hx : Optimal D h A z x) (hy : Optimal D h A z y)
    (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 < h a) (ha : 0 ≤ A)
    {s : ℕ} (wx : Window D s x) (wy : Window D s y) :
    level D y ≤ level D x + 1 := by
  let P i := rankOf D (x i) < rankOf D (y i)
  have bad {i j : Fin d} (hi : P i) (hj : P j) (hij : i < j) : False := by
    let k : Fin d := ⟨i.val + 1,by omega⟩
    have h₁ := rank_offsets hx.1 (show k ≤ j by change i.val + 1 ≤ j.val; omega)
    change rankOf D (x k) - k.val ≤ rankOf D (x j) - j.val at h₁
    have hj' := wx j
    have hk := wx k
    have h₂ := wy i
    have h₃ := wx i
    have h₄ := wy j
    have hk' : k.val = i.val + 1 := rfl
    unfold P at hi hj
    have he : rankOf D (x k) = rankOf D (y i) := by omega
    exact adjacent_forbidden hx hy hz hh ha hk' (le_antisymm
      ((rank_order (hx.1.2 k) (hy.1.2 i)).mp he.le)
      ((rank_order (hy.1.2 i) (hx.1.2 k)).mp he.ge))
  have h₀ : (univ.filter P).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    rcases lt_trichotomy i j with h | h | h
    · exact (bad (mem_filter.mp hi).2 (mem_filter.mp hj).2 h).elim
    · exact h
    · exact (bad (mem_filter.mp hj).2 (mem_filter.mp hi).2 h).elim
  have he : (∑ i, (rankOf D (y i) - i.val)) ≤
      ∑ i, ((rankOf D (x i) - i.val) + if P i then 1 else 0) := by
    refine sum_le_sum fun i _ => ?_
    have h₁ := wx i
    have h₂ := wy i
    unfold P
    split <;> omega
  rw [sum_add_distrib,sum_boole,Nat.cast_id] at he
  exact he.trans (Nat.add_le_add_left h₀ _)

theorem level_unique (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 ≤ h a)
    (ha : 0 ≤ A) (hx : Optimal D h A z x)
    (hl : ∀ y : Fin d → ℝ, Optimal D h A z y → level D y = level D x) : Solo D h A z x := by
  refine ⟨hx,fun y hy => ?_⟩
  have hm := (tie_lattice hx hy hz hh ha).1
  have he : (fun i => min (x i) (y i)) = x :=
    by_contra fun hn => (level_strict hm.1 hx.1 (fun _ => min_le_left _ _) hn).ne (hl _ hm)
  have he' : (fun i => min (x i) (y i)) = y :=
    by_contra fun hn => (level_strict hm.1 hy.1 (fun _ => min_le_right _ _) hn).ne
      ((hl _ hm).trans (hl y hy).symm)
  exact he'.symm.trans he

theorem closed_levels (D : Finset ℝ) (h : ℝ → ℝ) (z : ℝ) (d : ℕ) (P : ℕ → Prop) :
    IsClosed {a | ∃ x : Fin d → ℝ, Optimal D h a z x ∧ P (level D x)} := by
  classical
  let S := (menu D d).filter fun x => P (level D x)
  let U (x : Fin d → ℝ) := ⋂ y : Fin d → ℝ, ⋂ (_ : Design D y), {a : ℝ | radius h a x z ≤ radius h a y z}
  have hU : ∀ x ∈ S, IsClosed (U x) := by
    intro x _
    refine isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le ?_ ?_ <;>
      unfold radius <;> fun_prop
  convert isClosed_biUnion_finset hU using 1
  ext a
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,U,S,mem_filter,mem_menu,Optimal]
  exact ⟨fun ⟨x,⟨hx,h₀⟩,hp⟩ => ⟨x,⟨hx,hp⟩,h₀⟩,fun ⟨x,⟨hx,hp⟩,h₀⟩ => ⟨x,⟨hx,h₀⟩,hp⟩⟩

theorem fill_window (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 < h a)
    (ha : 0 ≤ A) (hab : A ≤ B) (hx : Optimal D h A z x) (hy : Optimal D h B z y)
    (hd : d ≤ D.card) {s : ℕ}
    (hw : ∀ c ∈ Set.Icc A B, ∀ u : Fin d → ℝ, Optimal D h c z u → Window D s u)
    {k : ℕ} (hk : level D x < k) (hk' : k < level D y) :
    ∃ c, 0 ≤ c ∧ ∃ u : Fin d → ℝ, Solo D h c z u ∧ level D u = k := by
  by_contra hn
  let U := {c | ∃ u : Fin d → ℝ, Optimal D h c z u ∧ level D u < k}
  let V := {c | ∃ u : Fin d → ℝ, Optimal D h c z u ∧ k < level D u}
  have cover : Set.Icc A B ⊆ U ∪ V := by
    intro c hc
    obtain ⟨u,hu⟩ := best h c z hd
    by_contra hmiss
    have ha' := ha.trans hc.1
    have he : ∀ v : Fin d → ℝ, Optimal D h c z v → level D v = k := by
      intro v hv
      exact le_antisymm (le_of_not_gt fun h₀ => hmiss (.inr ⟨v,hv,h₀⟩))
        (le_of_not_gt fun h₀ => hmiss (.inl ⟨v,hv,h₀⟩))
    exact hn ⟨c,ha',u,level_unique hz (fun a h => (hh a h).le) ha' hu
      (fun v hv => (he _ hv).trans (he _ hu).symm),he _ hu⟩
  obtain ⟨c,hc,⟨u,hu,hu'⟩,v,hv,hv'⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc U V (closed_levels D h z d (· < k))
      (closed_levels D h z d (k < ·)) cover ⟨A,⟨le_rfl,hab⟩,x,hx,hk⟩ ⟨B,⟨hab,le_rfl⟩,y,hy,hk'⟩
  have h₀ := window_jump hu hv hz hh (ha.trans hc.1) (hw c hc u hu) (hw c hc v hv)
  omega

end Exterior
