import Credit

namespace Harmonic

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rooted G}
variable (M : Mark R)

theorem Rooted.total (R : Rooted G) :
    12*index G=∑ x ∈ R.tail, rate (G.degree (R.par x)) (G.degree x) := by
  let g := fun x y => 1/((G.degree x:ℚ)+G.degree y)
  have A (x : V) :
      ∑ y ∈ G.neighborFinset x, g x y =
      (∑ y ∈ R.kids x, g x y) + if x=R.root then 0 else g (R.par x) x := by
    by_cases l : x=R.root
    · subst x; rw [R.rootNbr,ite_eq_left rfl,add_zero]
    rw [R.nbr l,Finset.sum_insert (R.notChild l),ite_eq_right l,add_comm]
    simp [g,add_comm]
  have t : index G=2*(∑ x ∈ R.tail, g (R.par x) x) := by
    change (∑ x, ∑ y ∈ G.neighborFinset x, g x y)=_
    simp only [A,Finset.sum_add_distrib,R.collect,two_mul]
    congr 1
    have S : R.tail=Finset.univ.filter (fun y => y ≠ R.root) := by ext; simp [Rooted.tail]
    rw [S,Finset.sum_filter]
    simp [ite_not]
  rw [t,←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold g rate
  ring

namespace Mark

noncomputable def bank := ∑ x ∈ R.tail, M.surplus x

theorem account : M.bank + M.origin + 7*((∑ x, M.cost x : ℕ)+ (M.extra:ℚ)) = 12*index G := by
  have l : (∑ x, M.down x)=∑ y ∈ R.tail, M.credit (G.degree (R.par y)) y :=
    R.collect (fun x y => M.credit (G.degree x) y)
  have q : (∑ x ∈ R.tail, M.down x)+M.down R.root=∑ x, M.down x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have w : (∑ x ∈ R.tail, (M.cost x:ℚ))+M.cost R.root=∑ x, (M.cost x:ℚ) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  rw [l] at q
  rw [R.total]
  unfold bank surplus origin
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  push_cast
  linarith

theorem safe : 0 ≤ M.bank := Finset.sum_nonneg fun _ e =>
  (M.nonneg (Finset.mem_erase.mp e).1).1

theorem save {x : V} (n : x ≠ R.root) : M.surplus x ≤ M.bank :=
  Finset.single_le_sum (f:=M.surplus)
    (fun _ a => (M.nonneg (Finset.mem_erase.mp a).1).1)
    (Finset.mem_erase.mpr ⟨n,Finset.mem_univ _⟩)

theorem pair {x y : V} (a : x ≠ R.root) (b : y ≠ R.root) (c : x ≠ y) :
    M.surplus x+M.surplus y ≤ M.bank := by
  have l : ({x,y} : Finset V) ⊆ R.tail := by simp [Finset.insert_subset_iff,Rooted.tail,a,b]
  have z := Finset.sum_le_sum_of_subset_of_nonneg (f:=M.surplus) l
    (fun _ q _ => (M.nonneg (Finset.mem_erase.mp q).1).1)
  simpa [c,bank] using z

theorem rootRequest (g : M.b R.root) :
    10-24/((G.degree R.root:ℚ)+1) ≤ M.origin := by
  unfold origin
  rw [M.downEq g,R.rootCount,←highTop,extra,ite_eq_left g]
  unfold cost
  split <;> push_cast <;> linarith

theorem rootSelected (a : M.a R.root) (g : ¬ M.b R.root) :
    6 ≤ M.origin ∧ (3 ≤ G.degree R.root → 8 ≤ M.origin) ∧
      (5 ≤ G.degree R.root → 10 ≤ M.origin) := by
  have z := M.downPlus a R.size
  rw [R.rootCount] at z
  have u := rootC R.size
  unfold origin cost extra
  rw [ite_eq_left a,ite_eq_right g]
  push_cast
  exact ⟨by linarith [u.1],fun b => by linarith [u.2.1 b],
    fun b => by linarith [u.2.2 b]⟩

theorem rootNeither (a : ¬ M.a R.root) (g : ¬ M.b R.root) : 10 ≤ M.origin := by
  have z := M.downMin R.root
  rw [R.rootCount] at z
  have u := floor R.size
  have v : (12:ℚ) ≤ (G.degree R.root:ℚ)*mid (G.degree R.root) := by
    norm_num [mid,rate] at u ⊢; exact u
  unfold origin cost extra
  rw [ite_eq_right a,ite_eq_right g]
  push_cast
  linarith

end Mark
end Harmonic
