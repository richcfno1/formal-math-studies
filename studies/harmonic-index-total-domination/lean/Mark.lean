import Basis

namespace Harmonic

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}

namespace Rooted

variable (R : Rooted G)

def build (D : ℕ) (x : V) : Prop :=
  G.dist x R.root < D ∧ ∃ y, ∃ _ : y ∈ R.kids x, ∀ z, ∀ _ : z ∈ R.kids y,
      G.dist x R.root < D → ¬ build D z
termination_by D-G.dist x R.root
decreasing_by
  rename_i hy hz b
  have := (R.child hy).2
  have := (R.child hz).2
  omega

end Rooted

structure Mark (R : Rooted G) where
  a : V → Prop
  b : V → Prop
  selected : ∀ x, a x ↔ ∃ y ∈ R.kids x, b y
  request : ∀ x, b x ↔ ∀ y ∈ R.kids x, ¬ a y

theorem markExists (R : Rooted G) : Nonempty (Mark R) := by
  let D := (Finset.univ : Finset V).sup (fun x => G.dist x R.root)+1
  have c (x : V) : G.dist x R.root < D :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=fun v => G.dist v R.root) (Finset.mem_univ x))
  exact ⟨R.build D,fun x => ∀ y ∈ R.kids x, ¬ R.build D y,fun x => by
      conv_lhs => rw [Rooted.build]
      simp only [c,true_and,true_implies,exists_prop],fun _ => Iff.rfl⟩

namespace Mark

variable {R : Rooted G} (M : Mark R)

noncomputable def cost (x : V) : ℕ := if M.a x then 1 else 0
noncomputable def extra : ℕ := if M.b R.root then 1 else 0

theorem totalUpper {t : ℕ} (p : Minimum G t) : t ≤ (∑ x, M.cost x) + M.extra := by
  let S := Finset.univ.filter M.a
  have cardS : S.card=∑ x, M.cost x := by simp [S,cost]
  have main (v : V) (n : v ≠ R.root ∨ ¬ M.b v) : ∃ u ∈ S, G.Adj v u := by
    by_cases q : M.b v
    · have g := n.resolve_right (not_not.mpr q)
      have z := (M.selected (R.par v)).mpr ⟨v,R.kid.mpr ⟨g,rfl⟩,q⟩
      exact ⟨R.par v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩,(R.back v g).1⟩
    rw [M.request] at q
    push Not at q
    obtain ⟨w,e,a⟩ := q
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,(R.child e).1⟩
  by_cases q : M.b R.root
  · obtain ⟨y,u⟩ := (G.degree_pos_iff_exists_adj R.root).mp (lt_of_lt_of_le (by decide) R.size)
    have h : Total G (insert y S) := by
      intro v
      by_cases g : v=R.root
      · exact ⟨y,Finset.mem_insert_self _ _,g ▸ u⟩
      obtain ⟨w,f,l⟩ := main v (Or.inl g)
      exact ⟨w,Finset.mem_insert_of_mem f,l⟩
    rw [← cardS,extra,ite_eq_left q]
    exact (p.2 _ h).trans (Finset.card_insert_le _ _)
  have h : Total G S := by
    intro v
    apply main
    by_cases g : v=R.root
    · exact Or.inr (g ▸ q)
    exact Or.inl g
  rw [←cardS,extra,ite_eq_right q,add_zero]
  exact p.2 S h

end Mark
end Harmonic
