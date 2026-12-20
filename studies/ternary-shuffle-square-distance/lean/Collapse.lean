import TwinsDef
namespace Twins
open Finset
variable {u : ℕ → Bool} {r m n : ℕ}

theorem compress (a b : Fin m → ℕ) (ma : Monotone a) (mb : Monotone b)
    (d : ∀ i, a i≤b i) (e : ∀ i, b i<r)
    (h : ∀ i, color u (a i) = color u (b i)) :
    ∃ (c : Chain u r) (f : Fin m → ℕ),
      ∀ i, f i<c.k ∧ a i = c.x (f i) ∧ b i = c.y (f i) := by
  let S := fun i => a i + b i
  let P := univ.image S
  let T := P.orderEmbOfFin rfl
  have A : ∀ i, ∃ j, S j=T i := by
    intro i
    obtain ⟨j,_,v⟩ := mem_image.mp (show T i∈P from orderEmbOfFin_mem _ _ i)
    exact ⟨j,v⟩
  choose g t using A
  have B : ∀ i, ∃ j, T j=S i := by
    intro i
    have p : S i∈Set.range T := by
      rw [show T=P.orderEmbOfFin rfl by rfl,range_orderEmbOfFin]
      exact mem_image_of_mem _ (mem_univ i)
    exact p
  choose f z using B
  have sub : StrictMono g := by
    intro i j ij
    by_contra! v
    have l := T.strictMono ij
    rw [← t i,← t j] at l
    exact l.not_ge (Nat.add_le_add (ma v) (mb v))
  let x := fun i : ℕ => if g' : i<P.card then a (g ⟨i,g'⟩) else 0
  let y := fun i : ℕ => if g' : i<P.card then b (g ⟨i,g'⟩) else 0
  have ex (i : ℕ) (g' : i<P.card) : x i = a (g ⟨i,g'⟩) := dite_eq_left g'
  have ey (i : ℕ) (g' : i<P.card) : y i = b (g ⟨i,g'⟩) := dite_eq_left g'
  have mx (i j : ℕ) (ij : i≤j) (g' : j<P.card) : x i≤x j := by
    rw [ex i (ij.trans_lt g'),ex j g']
    exact ma (sub.monotone ij)
  have my (i j : ℕ) (ij : i≤j) (g' : j<P.card) : y i≤y j := by
    rw [ey i (ij.trans_lt g'),ey j g']
    exact mb (sub.monotone ij)
  have st (i j : ℕ) (ij : i<j) (g' : j<P.card) : x i + y i < x j + y j := by
    have l : T ⟨i,by omega⟩ < T ⟨j,g'⟩ := T.strictMono ij
    rw [← t _,← t _] at l
    rw [ex i (by omega),ey i (by omega),ex j g',ey j g']
    exact l
  let c : Chain u r := ⟨P.card,x,y,
    fun i l => by rw [ex i l,ey i l]; exact d _,
    fun i l => by rw [ey i l]; exact e _,
    fun i l => by rw [ex i l,ey i l]; exact h _,mx,my,st⟩
  refine ⟨c,fun i => (f i).val,?_⟩
  intro i
  have eq := (t (f i)).trans (z i)
  change (f i).val<P.card ∧ a i=x (f i).val ∧ b i=y (f i).val
  rw [ex _ (f i).isLt,ey _ (f i).isLt]
  refine ⟨(f i).isLt,?_⟩
  change a i = a (g (f i)) ∧ b i = b (g (f i))
  unfold S at eq
  rcases le_total i (g (f i)) with v|v <;> have A' := ma v <;> have B' := mb v <;> omega

theorem count_index {f : Fin m → ℕ} {x : ℕ → ℕ} {a : Fin m → ℕ}
    (q : ∀ j, f j<n) (p : ∀ j, a j=x (f j)) (i : ℕ) :
    weight n x (fun j => (fibre f j).card) i = (fibre a i).card := by
  have t : ∀ j ∈ fibre a i, f j ∈ range n := fun j _ => mem_range.mpr (q j)
  rw [weight,card_eq_sum_ones (fibre a i),← sum_fiberwise_of_maps_to t]
  apply sum_congr rfl
  intro j _
  rw [←card_eq_sum_ones]
  by_cases e : x j=i
  · rw [ite_eq_left e]
    congr 1
    ext l
    simp only [fibre,mem_filter,mem_univ,true_and,p]
    exact ⟨fun d => ⟨by rw [d,e],d⟩,fun d => d.2⟩
  · rw [ite_eq_right e]
    symm
    apply card_eq_zero.mpr
    ext l
    simp only [fibre,mem_filter,mem_univ,true_and,p,notMem_empty,iff_false]
    rintro ⟨b,d⟩
    rw [d] at b
    exact e b

end Twins
