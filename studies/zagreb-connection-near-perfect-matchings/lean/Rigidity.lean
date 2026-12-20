import Model

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

variable {k r : ℕ} {A B : Finset V} {c : V}

theorem assembled (hn : Fintype.card V = 2 * (k + 1) + r) (ht : cut G A B)
    (ca : c ∈ A) (neigh : G.neighborFinset c = B)
    (u : Fin k → V) (unq : Function.Injective u) (ua : ∀ i, u i ∈ A.erase c)
    (p : Fin k ⊕ Fin (r+1) → V) (pn : Function.Injective p) (pb : ∀ a, p a ∈ B)
    (link : ∀ i y, G.Adj (u i) y ↔ y = p (.inl i)) :
    Nonempty (model k r ≃g G) := by
  let l : Option (Fin k) → V := fun x => x.elim c u
  have la (x) : l x ∈ A := by
    cases x with
    | none => exact ca
    | some i => exact (mem_erase.mp (ua i)).2
  have ln : Function.Injective l := by
    intro x y e
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some i => exact ((mem_erase.mp (ua i)).1 e.symm).elim
    | some i =>
      cases y with
      | none => exact ((mem_erase.mp (ua i)).1 e).elim
      | some j => exact congrArg some (unq (show u i = u j from e))
  have neq (x y) : l x ≠ p y := fun t => disjoint_left.mp (cut_disjoint ht) (la x) (t.symm ▸ pb y)
  let f := Sum.elim l p
  have inj : Function.Injective f := by
    intro x y e
    cases x <;> cases y
    · exact congrArg Sum.inl (ln e)
    · exact (neq _ _ e).elim
    · exact (neq _ _ e.symm).elim
    · exact congrArg Sum.inr (pn e)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,(size_nodes k r).trans hn.symm⟩
  have lr (x y) : G.Adj (l x) (p y) ↔ joined x y := by
    cases x with
    | none =>
      have ha := (G.mem_neighborFinset _ _).mp (show p y ∈ G.neighborFinset c by rw [neigh]; exact pb y)
      exact iff_true_intro ha
    | some i =>
      change G.Adj (u i) (p y) ↔ y = Sum.inl i
      rw [link,pn.eq_iff]
  refine ⟨⟨Equiv.ofBijective f bij,?_⟩⟩
  intro x y
  change G.Adj (f x) (f y) ↔ _
  cases x <;> cases y
  · exact iff_false_intro fun e => disjoint_left.mp (cut_disjoint ht) (la _)
      (ht.1.mem_of_mem_adj (la _) e)
  · exact lr _ _
  · exact (G.adj_comm _ _).trans (lr _ _)
  · exact iff_false_intro fun e => disjoint_left.mp (cut_disjoint ht) (ht.1.symm.mem_of_mem_adj (pb _) e)
      (pb _)

theorem enumerate_right (p : Fin k → V) (hp : Function.Injective p)
    (pb : ∀ i, p i ∈ B) (hb : #B = k + 1 + r) :
    ∃ q : Fin k ⊕ Fin (r+1) → V, Function.Injective q ∧ (∀ y, q y ∈ B) ∧
      ∀ i, q (.inl i) = p i := by
  let S := univ.image p
  have sub : S ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pb i
  have size : Fintype.card ↥(B \ S) = r+1 := by
    rw [Fintype.card_coe,card_sdiff_of_subset sub]
    unfold S
    rw [card_image_of_injective _ hp,card_univ,Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq size).symm
  have notrange (i j) : p i ≠ (e j).val := by
    intro eq
    exact (mem_sdiff.mp (e j).property).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  refine ⟨Sum.elim p (fun j => (e j).val), ?_, ?_, fun i => rfl⟩
  · intro x y he
    cases x <;> cases y
    · exact congrArg Sum.inl (hp he)
    · exact (notrange _ _ he).elim
    · exact (notrange _ _ he.symm).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext he))
  · intro y
    cases y with
    | inl i => exact pb i
    | inr j => exact (mem_sdiff.mp (e j).property).1


theorem rigid [Nontrivial V] (hm : 4 ≤ k + 1) (hn : Fintype.card V = 2 * (k+1) + r)
    (h : G.IsTree) (mat : hasMatching G (k+1)) (hc : G.degree c = k+1+r) :
    Nonempty (model k r ≃g G) := by
  obtain ⟨A,B,ht,ca,neigh,ha,hb⟩ := cut_from_centre hn h mat hc
  have tw := (right_twigs hm mat h ht ca neigh ha).2
  have size : Fintype.card ↥(A.erase c) = k := by
    rw [Fintype.card_coe,card_erase_of_mem ca,ha]; omega
  let e := (Fintype.equivFinOfCardEq size).symm
  let u (i : Fin k) := (e i).val
  have unq : Function.Injective u := fun _ _ eq => e.injective (Subtype.ext eq)
  have ua (i) : u i ∈ A.erase c := (e i).property
  have ex (i) : ∃! y, G.Adj (u i) y := by
    apply degree_eq_one_iff_existsUnique_adj.mp
    exact left_leaves h ht ca neigh _ (mem_erase.mp (ua i)).2 (mem_erase.mp (ua i)).1
  let p i := (ex i).exists.choose
  have link (i) : G.Adj (u i) (p i) := (ex i).exists.choose_spec
  have pb (i) : p i ∈ B := ht.1.mem_of_mem_adj (mem_erase.mp (ua i)).2 (link i)
  have pn : Function.Injective p := by
    intro i j eq
    have ec := (G.mem_neighborFinset _ _).mp (show p i ∈ G.neighborFinset c by rw [neigh]; exact pb i)
    have le : #((G.neighborFinset (p i)).erase c) ≤ 1 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ec.symm), card_neighborFinset_eq_degree]
      have := tw _ (pb i)
      omega
    apply unq
    exact card_le_one.mp le _ (mem_erase.mpr ⟨(mem_erase.mp (ua i)).1,
      (G.mem_neighborFinset _ _).mpr (link i).symm⟩) _
      (mem_erase.mpr ⟨(mem_erase.mp (ua j)).1,
        (G.mem_neighborFinset _ _).mpr (eq.symm ▸ (link j).symm)⟩)
  obtain ⟨q,qn,qb,qp⟩ := enumerate_right p pn pb hb
  apply assembled hn ht ca neigh u unq ua q qn qb
  intro i y
  rw [qp]
  exact ⟨fun a => (ex i).unique a (link i),fun t => t.symm ▸ link i⟩

end Zagreb
