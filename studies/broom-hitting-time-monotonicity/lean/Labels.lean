import Gain

/-! Invariance under relabeling, and passage to the literal unordered sum. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
variable {U : Type} [Fintype U] {G : Graph V} {F : Graph U} {e : V ≃ U}

def Relabel (G : Graph V) (F : Graph U) (e : V ≃ U) :=
  ∀ x y, y ∈ G.N x ↔ e y ∈ F.N (e x)

omit [Fintype U] [Fintype V] in
theorem Relabel.neighbor (r : Relabel G F e) (x : V) (a : U) (ha : a ∈ F.N (e x)) :
    ∃ y, ∃ _hy : y ∈ G.N x, e y=a :=
  ⟨e.symm a,(r _ _).mpr (by simpa),e.apply_symm_apply _⟩

omit [Fintype U] [Fintype V] in
theorem Relabel.degree (r : Relabel G F e) (x : V) : deg G x = deg F (e x) := by
  have m : #(G.N x) = #(F.N (e x)) :=
    card_bij (fun y _ => e y) (fun y hy => (r x y).mp hy)
      (fun _ _ _ _ h => e.injective h) (r.neighbor x)
  exact congrArg Nat.cast m

omit [Fintype U] [Fintype V] in
theorem Relabel.tail (r : Relabel G F e) (x y : V) (i : ℕ) :
    survive G y i x = survive F (e y) i (e x) := by
  induction i generalizing x with
  | zero => simp [survive,e.injective.eq_iff]
  | succ i ih =>
    have s : (∑ z ∈ G.N x, survive G y i z) = ∑ z ∈ F.N (e x), survive F (e y) i z :=
      sum_bij (fun z _ => e z) (fun z hz => (r x z).mp hz)
        (fun _ _ _ _ h => e.injective h) (r.neighbor x) (fun z _ => ih z)
    simp [survive,e.injective.eq_iff,r.degree,s]

omit [Fintype U] [Fintype V] in
theorem Relabel.hit (r : Relabel G F e) (x y : V) :
    H G x y = H F (e x) (e y) := by simp [H,trunc,r.tail]

theorem Relabel.index (r : Relabel G F e) : HT G = HT F := by
  unfold HT
  congr 1
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  refine Fintype.sum_equiv e _ _ (fun y => ?_)
  rw [J,J,r.hit,r.hit]

omit [Fintype U] [Fintype V] in
theorem Relabel.connected (r : Relabel G F e) (c : Connected G) : Connected F := by
  intro y
  obtain ⟨v,z,t⟩ := c (e.symm y)
  refine ⟨v ∘ e.symm,z,?_⟩
  intro x ne
  obtain ⟨u,m,l⟩ := t (e.symm x) (by exact e.symm.injective.ne ne)
  exact ⟨e u,by simpa using (r _ _).mp m,by simpa using l⟩

def unordered (G : Graph V) (label : V → ℕ) :=
  ∑ x, ∑ y ∈ univ.filter (fun y => label x < label y), max (H G x y) (H G y x)

theorem literal_HT (G : Graph V) (label : V → ℕ) (inj : Function.Injective label) :
    HT G = unordered G label := by
  let f (x y : V) := if label x < label y then J G x y else 0
  have split (x y : V) : J G x y = f x y + f y x := by
    unfold f J
    rcases lt_trichotomy (label x) (label y) with h | h | h
    · simp [h,not_lt.mpr h.le]
    · rw [inj h]; simp
    · simp [h,not_lt.mpr h.le,max_comm]
  have u : unordered G label = ∑ x, ∑ y, f x y :=
    sum_congr rfl (fun _ _ => sum_filter _ _)
  rw [u,HT,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  calc
    _ = ∑ x, ∑ y, (f x y + f y x) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => split x y
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun x y => f y x)]

end
end Broom
