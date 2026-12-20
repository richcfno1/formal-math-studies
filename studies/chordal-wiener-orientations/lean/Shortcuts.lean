import Density

namespace Wiener
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G D : Rel V} {z : V} {n M : ℕ} {p : ℕ → V}

/-- Only two local facts about the base will be needed. -/
structure LocalBase (G : Rel V) (z : V) : Prop where
  simple : Simple G
  apex : ∀ u, u ≠ z → G u z
  four : ∀ u, u ≠ z → (univ.filter fun v : V => v ≠ z ∧ G u v).card ≤ 4
  triangle : ∀ u v, u ≠ z → v ≠ z → G u v → ∃ w, w ≠ z ∧ G u w ∧ G v w

theorem LocalBase.hub (g : LocalBase G z) (o : Orientation G D) : Hub D z :=
  fun u hu => (o.edge u z).mp (g.apex u hu)

omit [Fintype V] in
theorem Frame.base (c : Frame D z M p) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ M) :
    p i ≠ z := by
  intro e
  have a := c.inj hi (Nat.zero_le M) (e.trans c.apex.symm)
  omega

theorem Frame.row_segment (c : Frame D z M p) (s : Strong D) (b : Hub D z)
    (i l r d : ℕ) (lo : 1 ≤ i) (il : i < l) (lr : l ≤ r) (rm : r ≤ M)
    (close : ∀ j ∈ Icc l r, dist D (p i) (p j) ≤ d) :
    ((r:ℤ)+1-l) * ((i:ℤ)+2-d) ≤ gain D z (p i) := by
  have cnt : ((Icc l r).card:ℤ) = (r:ℤ)+1-l := by
    rw [Nat.card_Icc]; omega
  rw [← cnt,← nsmul_eq_mul,← sum_const]
  apply sum_injected (p:=p) (credit_nonneg b s (p i))
  · intro j hj k hk
    exact c.inj (le_trans (mem_Icc.mp hj).2 rm) (le_trans (mem_Icc.mp hk).2 rm)
  · intro j hj
    have ht := close j hj
    rw [mem_Icc] at hj
    unfold credit
    rw [c.level i (by omega),c.level j (by omega)]
    split <;> omega

/-- No long ascending chord can originate at a high, inexpensive row. -/
theorem Frame.chord_bound (c : Frame D z M p) (s : Strong D) (b : Hub D z)
    (huge : 10^20 ≤ n) (i j : ℕ) (hi : n < 10000*i)
    (cheap : gain D z (p i) < 500000*(n:ℤ)) (hj : j ≤ M)
    (arc : D (p i) (p j)) : j ≤ i+10^10 := by
  by_contra bad
  have close : ∀ k ∈ Icc (j+1-10^10) j, dist D (p i) (p k) ≤ 10^10 := by
    intro k hk
    rw [mem_Icc] at hk
    have f := c.desc s k j (by omega) (by omega) hj
    have d := s.tri (p i) (p j) (p k)
    have e := (Walk.one arc).bound
    omega
  have row := c.row_segment s b i _ _ _ (by omega) (by omega) (by omega) hj close
  rw [show (j:ℤ)+1-((j+1-10^10:ℕ):ℤ) = 10^10 by omega] at row
  omega

/-- High geodesic vertices with a bounded row sum. -/
def goodSet (D : Rel V) (z : V) (p : ℕ → V) (M n : ℕ) : Finset V :=
  ((Icc (n/10000+1) M).image p).filter fun u => gain D z u < 500000*(n:ℤ)

theorem goodSet_spec {u : V} (hu : u ∈ goodSet D z p M n) :
    ∃ i : ℕ, n < 10000*i ∧ i ≤ M ∧ p i = u ∧ gain D z (p i) < 500000*(n:ℤ) := by
  obtain ⟨a,b⟩ := mem_filter.mp hu
  obtain ⟨i,hi,e⟩ := mem_image.mp a
  rw [mem_Icc] at hi
  exact ⟨i,by omega,hi.2,e,e.symm ▸ b⟩

def closed (G : Rel V) (z u : V) : Finset V :=
  if u = z then ∅ else insert u (univ.filter fun v : V => v ≠ z ∧ G u v)

def dirty (G D : Rel V) (z : V) (p : ℕ → V) (M n : ℕ) : Finset V :=
  (univ \ goodSet D z p M n).biUnion (closed G z)

theorem clean_neighbors {u v : V} (g : LocalBase G z)
    (clean : u ∉ dirty G D z p M n) (hu : u ≠ z) (hv : v ≠ z) (a : u=v ∨ G u v) :
    v ∈ goodSet D z p M n := by
  by_contra h
  apply clean
  apply mem_biUnion.mpr
  refine ⟨v,mem_sdiff.mpr ⟨mem_univ v,h⟩,?_⟩
  rw [closed,ite_eq_right hv,mem_insert]
  exact a.imp_right (fun e => mem_filter.mpr ⟨mem_univ _,hu,g.simple.symm _ _ e⟩)

/-- Every clean level permits a bounded-cost step against the geodesic. -/
theorem Frame.up (c : Frame D z M p) (s : Strong D) (g : LocalBase G z)
    (o : Orientation G D) (huge : 10^20 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi' : i < M)
    (clean : p i ∉ dirty G D z p M n) : dist D (p i) (p (i+1)) ≤ 10^10 := by
  have lo := c.base i hi hi'.le
  have hi1 := c.base (i+1) (by omega) hi'
  have edge := (o.edge (p i) (p (i+1))).mpr (Or.inr (c.step i hi hi'))
  obtain ⟨w,hw,uw,vw⟩ := g.triangle _ _ lo hi1 edge
  obtain ⟨k,hk,km,ek,cost⟩ := goodSet_spec (clean_neighbors g clean lo hw (Or.inr uw))
  subst w
  have ne1 : k ≠ i := by rintro rfl; exact g.simple.loopless _ uw
  have ne2 : k ≠ i+1 := by rintro rfl; exact g.simple.loopless _ vw
  have b := g.hub o
  have d1 := c.distance i hi hi'.le
  have d2 := c.distance (i+1) (by omega) hi'
  have d3 := c.distance k (by omega) km
  by_cases left : k < i
  · have arc : D (p k) (p (i+1)) := by
      rcases (o.edge _ _).mp vw with a | a
      · have r := s.tri (p (i+1)) (p k) z
        have l := (Walk.one a).bound
        omega
      · exact a
    have lim := c.chord_bound s b huge k (i+1) hk cost hi' arc
    have desc := c.desc s k i (by omega) left.le hi'.le
    have t := s.tri (p i) (p k) (p (i+1))
    have e := (Walk.one arc).bound
    omega
  · have arc : D (p i) (p k) := by
      rcases (o.edge _ _).mp uw with a | a
      · exact a
      · have r := s.tri (p k) (p i) z
        have l := (Walk.one a).bound
        omega
    obtain ⟨j,hj,jm,ej,low⟩ := goodSet_spec (clean_neighbors g clean lo lo (Or.inl rfl))
    have eq := c.inj jm hi'.le ej
    subst j
    have lim := c.chord_bound s b huge i k hj low km arc
    have desc := c.desc s (i+1) k (by omega) (by omega) km
    have t := s.tri (p i) (p k) (p (i+1))
    have e := (Walk.one arc).bound
    omega

end
end Wiener
