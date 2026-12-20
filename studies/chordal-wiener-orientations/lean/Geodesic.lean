import Graph

namespace Wiener
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G D : Rel V} {x y z : V} {n m : ℕ}

/-- A geodesic is indexed by distance from its last vertex. -/
structure Chain (D : Rel V) (z : V) (m : ℕ) (p : ℕ → V) : Prop where
  levels : ∀ i, i ≤ m → dist D (p i) z = i
  step : ∀ i, i < m → D (p (i+1)) (p i)

theorem Walk.chain (h : Walk D x z n) (e : dist D x z = n) :
    ∃ p, Chain D z n p ∧ p n = x := by
  induction h with
  | refl u => exact ⟨fun _ => u,⟨fun i hi => by simp [dist_self,show i = 0 by omega],
      fun i hi => by omega⟩,rfl⟩
  | @cons u v w k edge tail ih =>
    have f := tail.bound
    have g := (Walk.cons edge tail.reach.shortest).bound
    obtain ⟨p,c,ep⟩ := ih (by omega)
    refine ⟨fun i => if i = k+1 then u else p i,⟨?_,?_⟩,by simp⟩
    · intro i hi
      split
      · subst i; exact e
      · exact c.levels i (by omega)
    · intro i hi
      by_cases a : i = k
      · subst i; simpa [ep] using edge
      · simp only [ite_eq_right (show i+1 ≠ k+1 by omega),ite_eq_right (show i ≠ k+1 by omega)]
        exact c.step i (by omega)

theorem Chain.desc {p : ℕ → V} (c : Chain D z n p) (s : Strong D) (i j : ℕ)
    (lo : i ≤ j) (hi : j ≤ n) : dist D (p j) (p i) ≤ j-i := by
  induction j with
  | zero => simp [show i = 0 by omega,dist_self]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e,dist_self]
    · have a := (Walk.one (c.step j hi)).bound
      have b := s.tri (p (j+1)) (p j) (p i)
      have f := ih (by omega) (by omega)
      omega

def h (D : Rel V) (z u : V) := dist D u z - 1
def t (D : Rel V) (z u : V) := h D z u + h (rev D) z u

def Hub (D : Rel V) (z : V) : Prop := ∀ u, u ≠ z → D u z ∨ D z u

theorem Hub.split (b : Hub D z) (s : Strong D) (u : V) :
    h D z u = 0 ∨ h (rev D) z u = 0 := by
  unfold h
  rw [s.rev_dist]
  by_cases e : u = z
  · simp [e,dist_self]
  rcases b u e with a | a <;> have l := (Walk.one a).bound <;> omega

/-- The row correction along a shortest route to the hub. -/
def saving (D : Rel V) (z u v : V) : ℤ :=
  if 0 < h D z v ∧ dist D u v + h D z v ≤ h D z u then (h D z v : ℤ) else 0

/-- Extra slack on pairs with positive, strictly increasing level. -/
def credit (D : Rel V) (z u v : V) : ℤ :=
  if 0 < h D z u ∧ h D z u < h D z v then
    (h D z u : ℤ) + 2 - dist D u v else 0

def gain [Fintype V] (D : Rel V) (z u : V) := ∑ v, credit D z u v

theorem credit_nonneg (b : Hub D z) (s : Strong D) (u v : V) : 0 ≤ credit D z u v := by
  have l := b.split s v
  have a := s.tri u z v
  unfold credit
  split
  · unfold h at *
    rw [s.rev_dist] at l
    omega
  · exact le_rfl

theorem gain_nonneg [Fintype V] (b : Hub D z) (s : Strong D) (u : V) :
    0 ≤ gain D z u := Finset.sum_nonneg fun v _ => credit_nonneg b s u v

theorem pair_bound (b : Hub D z) (s : Strong D) (u v : V) :
    (dist D u v : ℤ) + credit D z u v + saving D z u v + saving (rev D) z v u ≤
      (h D z u : ℤ) + h (rev D) z v + 2 := by
  have a := b.split s u
  have c := b.split s v
  have f := s.tri u z v
  unfold credit saving
  rw [s.rev_dist]
  unfold h at *
  simp only [s.rev_dist] at *
  split_ifs <;> omega

theorem sum_injected {α β : Type} [Fintype β] {I : Finset α} {p : α → β}
    {a : α → ℤ} {b : β → ℤ} (nonneg : ∀ y, 0 ≤ b y) (inj : Set.InjOn p ↑I)
    (ht : ∀ i ∈ I, a i ≤ b (p i)) : ∑ i ∈ I, a i ≤ ∑ y, b y := by
  calc
    _ ≤ ∑ i ∈ I, b (p i) := sum_le_sum ht
    _ = ∑ y ∈ I.image p, b y := (sum_image inj).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg nonneg

theorem twice_levels (n : ℕ) : 2*(∑ i ∈ Icc 1 n, (i:ℤ)) = (n:ℤ)*((n:ℤ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),mul_add,ih]
    push_cast
    ring

theorem row_bound [Fintype V] (s : Strong D) (z u : V) :
    (h D z u : ℤ)*((h D z u : ℤ)+1) ≤ 2*∑ v, saving D z u v := by
  obtain ⟨p,c,ep⟩ := (s u z).shortest.chain rfl
  have heights (i : ℕ) (hi : i ∈ Icc 1 (h D z u)) : h D z (p (i+1)) = i := by
    rw [mem_Icc] at hi
    unfold h at *
    rw [c.levels (i+1) (by omega)]
    omega
  have part : ∑ i ∈ Icc 1 (h D z u), (i:ℤ) ≤ ∑ v, saving D z u v := by
    apply sum_injected (p:=fun i => p (i+1))
    · intro v; unfold saving; split <;> omega
    · intro i hi j hj e
      exact (heights i hi).symm.trans ((congrArg (h D z) e).trans (heights j hj))
    · intro i hi
      have hh := heights i hi
      rw [mem_Icc] at hi
      have a := c.desc s (i+1) (dist D u z) (by unfold h at hi; omega) le_rfl
      rw [ep] at a
      unfold saving
      rw [hh]
      split
      · exact le_rfl
      · unfold h at *; omega
  nlinarith [twice_levels (h D z u), Int.natCast_nonneg (h D z u)]

end
end Wiener
