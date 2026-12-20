import Average

/-! All equality cases and matching constructions. -/
namespace ColoredF5
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {S : Finset V} {I : Finset C} {H : Family V C} {i j : C}

def full (S : Finset V) (I : Finset C) (H : Family V C) :=
  ∀ i ∈ I, H i = triples S
def common (S : Finset V) (I : Finset C) (H : Family V C) :=
  ∃ v ∈ S, ∀ i ∈ I, H i = star S v
def mono (S : Finset V) (I : Finset C) (H : Family V C) :=
  ∃ i ∈ I, H i = triples S ∧ ∀ j ∈ I, i ≠ j → H j = ∅

theorem full_valid (n : S.card ≤ 4) (I : Finset C) :
    Valid S I (fun _ => triples S) := by
  refine ⟨fun _ _ => Subset.rfl,?_⟩
  intro a b c d x q i hi j hj k hk p r t
  have y := (mem_powersetCard.mp p).1
  have z := (mem_powersetCard.mp r).1
  have u := (mem_powersetCard.mp t).1
  have aS : a ∈ S := y (by simp)
  have bS : b ∈ S := y (by simp)
  have cS : c ∈ S := y (by simp)
  have dS : d ∈ S := z (by simp)
  have xS : x ∈ S := u (by simp)
  have l : ({a,b,c,d,x} : Finset V) ⊆ S :=
    insert_subset aS (insert_subset bS (insert_subset cS (insert_subset dS
      (singleton_subset_iff.mpr xS))))
  obtain ⟨ab,ac,ad,ax,bc,bd,bx,cd,cx,dx⟩ := q
  have h := card_le_card l
  simp [card_insert_of_notMem,ab,ac,ad,ax,bc,bd,bx,cd,cx,dx] at h
  omega

theorem mono_valid (S : Finset V) (I : Finset C) (i : C) :
    Valid S I (fun j => if j = i then triples S else ∅) := by
  constructor
  · intro j _
    dsimp only
    split <;> simp
  intro a b c d x q j hj k hk l hl p r t
  dsimp only at p r t
  split_ifs at p r t <;> simp_all

omit [DecidableEq C] [DecidableEq V] in
theorem full.size (a : full S I H) : total I H = I.card * S.card.choose 3 := by
  rw [total,sum_eq_card_nsmul (b := S.card.choose 3) (fun i hi => by
    rw [a i hi,triples,card_powersetCard]),nsmul_eq_mul,Nat.cast_id]

omit [DecidableEq C] in
theorem common.size (a : common S I H) : total I H = I.card * (S.card-1).choose 2 := by
  obtain ⟨v,hv,m⟩ := a
  rw [total,sum_eq_card_nsmul (b := (S.card-1).choose 2) (fun i hi => by
    rw [m i hi,card_star hv]),nsmul_eq_mul,Nat.cast_id]

omit [DecidableEq V] [DecidableEq C] in
theorem mono.size (a : mono S I H) : total I H = S.card.choose 3 := by
  obtain ⟨i,hi,e,r⟩ := a
  rw [total,sum_eq_single_of_mem i hi,e,triples,card_powersetCard]
  intro j hj h
  rw [r j hj h.symm,card_empty]

theorem Valid.all (h : Valid S I H) :
    total I H ≤ I.card * S.card.choose 3 ∧
    (total I H = I.card * S.card.choose 3 → full S I H) := by
  have le : ∀ i ∈ I, #(H i) ≤ #(triples S) := fun i hi => card_le_card (h.1 i hi)
  have e : ∑ _i ∈ I, #(triples S) = I.card * S.card.choose 3 := by simp [triples]
  rw [← e,total]
  refine ⟨sum_le_sum le,?_⟩
  intro eq i hi
  exact eq_of_subset_of_card_le (h.1 _ hi) ((sum_eq_sum_iff_of_le le).mp eq i hi).ge

omit [DecidableEq C] [DecidableEq V] in
theorem mono_of_two (p : I.card = 2) (hi : i ∈ I) (hj : j ∈ I) (d : i ≠ j)
    (x : H i = triples S) (y : H j = ∅) : mono S I H := by
  classical
  have e : ({i,j} : Finset C) = I := eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [d,p,card_insert_of_notMem])
  refine ⟨i,hi,x,?_⟩
  intro k hk a
  rw [← e,mem_insert,mem_singleton] at hk
  exact (hk.resolve_left (Ne.symm a)) ▸ y

theorem Valid.small (h : Valid S I H) (lo : 5 ≤ S.card) (hi : S.card ≤ 6)
    (p : 2 ≤ I.card) :
    total I H ≤ I.card * (S.card-1).choose 2 ∧
    (total I H = I.card * (S.card-1).choose 2 →
      common S I H ∨ S.card = 6 ∧ I.card = 2 ∧ mono S I H) := by
  let r := (S.card-1).choose 2
  have a : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #(H i) + #(H j) ≤ 2*r := by
    intro i u j v d
    rw [← h.pair_mass u v]
    have g := h.good u v d
    rcases (show S.card = 5 ∨ S.card = 6 by omega) with z|z
    · have m : 2*r = 12 := by unfold r; rw [z]; decide
      rw [m]; exact (g.on5 z).1
    · have m : 2*r = 20 := by unfold r; rw [z]; decide
      rw [m]; exact (g.on6 z).1
  have q := average p a
  rw [mul_left_comm I.card 2] at q
  refine ⟨Nat.le_of_mul_le_mul_left q.1 (by decide),?_⟩
  intro eq
  have sat := q.2 (congrArg (2*·) eq)
  by_cases plainPair : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ plain (pair H i j) S
  · obtain ⟨i,u,j,v,d,l⟩ := plainPair
    have col := h.one_color lo u v d l
    have m := sat i u j v d
    have n : S.card = 6 := by
      by_contra e
      have k : S.card = 5 := by omega
      rw [show 2*r = 12 by unfold r; rw [k]; decide] at m
      have y : #(triples S) = 10 := by rw [triples,card_powersetCard,k]; decide
      rcases col with t|t <;> rw [t.1,t.2,card_empty,y] at m <;> omega
    have z : I.card = 2 := by
      by_contra t
      have l₁ := same_size (show 3 ≤ I.card by omega) sat u
      have l₂ := same_size (show 3 ≤ I.card by omega) sat v
      have y : r = 10 := by unfold r; rw [n]; decide
      rcases col with t|t
      · rw [t.2,card_empty] at l₂; omega
      · rw [t.2,card_empty] at l₁; omega
    refine Or.inr ⟨n,z,?_⟩
    rcases col with t|t
    · exact mono_of_two z u v d t.1 t.2
    · exact mono_of_two z v u d.symm t.1 t.2
  have both : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ v ∈ S, H i = star S v ∧ H j = star S v := by
    intro i u j v d
    apply doubled.both (h.1 _ u) (h.1 _ v)
    have g := h.good u v d
    have m := (h.pair_mass u v).trans (sat i u j v d)
    rcases (show S.card = 5 ∨ S.card = 6 by omega) with z|z
    · rw [show 2*r = 12 by unfold r; rw [z]; decide] at m
      exact (g.on5 z).2 m
    · rw [show 2*r = 20 by unfold r; rw [z]; decide] at m
      exact ((g.on6 z).2 m).resolve_right (fun t => plainPair ⟨i,u,j,v,d,t⟩)
  obtain ⟨i,u,j,v,d⟩ := one_lt_card.mp p
  obtain ⟨x,hx,y,_⟩ := both i u j v d
  refine Or.inl ⟨x,hx,?_⟩
  intro k hk
  by_cases e : i = k
  · exact e ▸ y
  obtain ⟨_,_,f,g⟩ := both i u k hk e
  exact g.trans (f.symm.trans y)

end ColoredF5
