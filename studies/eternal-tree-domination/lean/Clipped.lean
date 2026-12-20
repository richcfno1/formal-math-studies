import Examples

namespace Guards

open SimpleGraph

theorem restriction {V : Type} {G : SimpleGraph V} {s : Set V}
    (h : G.IsTree) (c : (G.induce s).Connected) (x y : s) :
    (G.induce s).dist x y=G.dist x.val y.val := by
  let f : (G.induce s) ↪g G := Embedding.induce s
  obtain ⟨p,a,b⟩ := c.exists_path_of_dist x y
  obtain ⟨q,d,e⟩ := h.connected.exists_path_of_dist (f x) (f y)
  have t : (p.map f.toHom).IsPath := Walk.IsPath.map f.injective a
  have z := (h.existsUnique_path (f x) (f y)).unique t d
  change (G.induce s).dist x y=G.dist (f x) (f y)
  rw [← b,← e,← z,Walk.length_map]

namespace Uneven

open Spider
open scoped Classical

def limbs (m k : ℕ) : Set (V (m+3) (k+1)) :=
  {x | depth x ≤ k ∨ ∃ u : Ray (m+3) (k+1), x=some u ∧ u.1.val<2}

abbrev W (m k : ℕ) := ↥(limbs m k)

noncomputable instance (m k : ℕ) : Fintype (W m k) := Fintype.ofFinite _

def net (m k : ℕ) := (tree (m+3) (k+1)).induce (limbs m k)

variable {m k : ℕ}

def hub (m k : ℕ) : W m k := ⟨none,Or.inl (Nat.zero_le _)⟩

def inner (u : Ray (m+3) (k+1)) : W m k :=
  ⟨parent u,Or.inl (by rw [rises]; omega)⟩

theorem reaches_hub (x : V (m+3) (k+1)) (t : x ∈ limbs m k) :
    (net m k).Reachable (hub m k) ⟨x,t⟩ := by
  cases x with
  | none => exact .rfl
  | some u =>
    have a : (net m k).Adj (inner u) ⟨some u,t⟩ := (Spider.edge u).symm
    exact (reaches_hub (parent u) (inner u).property).trans a.reachable
termination_by depth x
decreasing_by subst x; rw [rises]; exact Nat.lt_succ_self _

theorem joined (m k : ℕ) : (net m k).Connected :=
  ((net m k).connected_iff_exists_forall_reachable).mpr ⟨hub _ _,fun x => reaches_hub x.val x.property⟩

theorem tree_net (m k : ℕ) : (net m k).IsTree :=
  ⟨joined m k,(isTree _ _).isAcyclic.induce _⟩

theorem distance (x y : W m k) :
    (net m k).dist x y=(tree (m+3) (k+1)).dist x.val y.val :=
  restriction (isTree _ _) (joined _ _) x y

def leg (m : ℕ) (i : Fin 2) : Fin (m+3) := ⟨i.val,by omega⟩

def long (m k : ℕ) (i : Fin 2) (x : Fin (k+1)) : W m k :=
  ⟨pt (leg m i) x,Or.inr ⟨_,rfl,i.isLt⟩⟩

def stub (m : ℕ) (h : 0<k) (i : Fin (m+3)) : W m k :=
  ⟨pt i ⟨k-1,by omega⟩,Or.inl (by simp [pt,depth]; omega)⟩

theorem spread (m : ℕ) (h : 0<k) :
    Separated (net m k) (k/2) (stub m h) := by
  intro i j ne
  rw [distance]
  have b := lower (stub m h i).val (stub m h j).val
  exact lt_of_lt_of_le (by simp [D,stub,pt,ne]; omega) b

theorem many (m : ℕ) (h : 0<k) : m+3 ≤ gamma (net m k) (k/2) :=
  packing_bound (joined _ _) (spread m h)

end Uneven
end Guards
