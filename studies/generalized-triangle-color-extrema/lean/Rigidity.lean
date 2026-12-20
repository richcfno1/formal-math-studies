import Stability

/-! Color rigidity of a section with one copy of every triple.
A color present on one edge propagates along single-vertex exchanges. -/
namespace ColoredF5
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {S : Finset V} {I : Finset C} {H : Family V C} {i j : C}

omit [DecidableEq C] in
theorem plain.covers (q : plain (pair H i j) S) {e : Finset V} (he : e ∈ triples S) :
    e ∈ H i ∨ e ∈ H j := by
  have u := q e he
  simp only [pair,bit] at u
  split_ifs at u <;> first | omega | tauto

theorem Valid.exchange (h : Valid S I H) (n : 5 ≤ S.card) (a : i ∈ I) (b : j ∈ I)
    (d : i ≠ j) (q : plain (pair H i j) S)
    {E : Finset V} (r : E ∈ H i) {x y : V} (hx : x ∈ E) (hy : y ∈ S) (ny : y ∉ E) :
    insert y (E.erase x) ∈ H i := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (h.1 _ a r)
  have k : #(E.erase x) = 2 := by rw [card_erase_of_mem hx,sz]
  obtain ⟨u,v,uv,p⟩ := card_eq_two.mp k
  have orig : E = {u,v,x} := by
    simpa only [insert_comm x u,pair_comm x v,p] using (insert_erase hx).symm
  have xn : x ∉ ({u,v} : Finset V) := by rw [← p]; exact notMem_erase _ _
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert y E) < S.card by rw [card_insert_of_notMem ny,sz]; omega)
  rw [p,insert_comm y u,pair_comm y v]
  have uu : u ∈ E := by rw [orig]; simp
  have vv : v ∈ E := by rw [orig]; simp
  have nn : y ≠ w ∧ w ∉ E := by simpa [ne_comm] using nw
  have ok : distinct u v x y w := by
    simp only [mem_insert,mem_singleton] at xn
    unfold distinct; grind
  have m : ({u,v,y} : Finset V) ∈ triples S := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset (sub uu) (insert_subset (sub vv) (singleton_subset_iff.mpr hy)),card_eq_three.mpr ⟨u,v,y,uv,?_,?_,rfl⟩⟩ <;> grind
  have t : ({x,y,w} : Finset V) ∈ triples S := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset (sub hx) (insert_subset hy (singleton_subset_iff.mpr hw)),card_eq_three.mpr ⟨x,y,w,?_,?_,?_,rfl⟩⟩ <;> grind
  rcases q.covers m with h'|h'
  · exact h'
  rw [orig] at r
  rcases q.covers t with g|g
  · exact False.elim (h.2 u v x y w ok i a j b i a r h' g
      (by simp [d,d.symm,card_insert_of_notMem]))
  · exact False.elim (h.2 u v x y w ok i a j b j b r h' g
      (by simp [d,card_insert_of_notMem]))

theorem Valid.filled (h : Valid S I H) (n : 5 ≤ S.card) (a : i ∈ I) (b : j ∈ I)
    (d : i ≠ j) (q : plain (pair H i j) S) (p : (H i).Nonempty) : H i = triples S := by
  refine Subset.antisymm (h.1 _ a) ?_
  intro F hf
  obtain ⟨sf,cf⟩ := mem_powersetCard.mp hf
  obtain ⟨E,r,top⟩ := exists_max_image (H i) (fun E => #(E ∩ F)) p
  have ce := (mem_powersetCard.mp (h.1 _ a r)).2
  by_cases eq : E = F
  · exact eq ▸ r
  obtain ⟨x,hx,nx⟩ := not_subset.mp
    (show ¬ E ⊆ F from fun g => eq (eq_of_subset_of_card_le g (by omega)))
  obtain ⟨y,hy,ny⟩ := not_subset.mp
    (show ¬ F ⊆ E from fun g => eq (eq_of_subset_of_card_le g (by omega)).symm)
  have l := top _ (h.exchange n a b d q r hx (sf hy) ny)
  have g : E ∩ F ⊂ insert y (E.erase x) ∩ F := by
    rw [ssubset_def]
    refine ⟨?_,fun t => ny (mem_inter.mp (t (mem_inter.mpr ⟨mem_insert_self ..,hy⟩))).1⟩
    intro z hz
    obtain ⟨u,v⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => nx (e ▸ v),u⟩),v⟩
  exact False.elim (not_lt_of_ge l (card_lt_card g))

theorem Valid.one_color (h : Valid S I H) (n : 5 ≤ S.card) (a : i ∈ I) (b : j ∈ I)
    (d : i ≠ j) (q : plain (pair H i j) S) :
    (H i = triples S ∧ H j = ∅) ∨ (H j = triples S ∧ H i = ∅) := by
  by_cases g : (H i).Nonempty
  · have e := h.filled n a b d q g
    refine Or.inl ⟨e,eq_empty_of_forall_notMem ?_⟩
    intro t ht
    have u := h.1 _ b ht
    have v := q t u
    simp [pair,bit,e,u,ht] at v
  · have e := not_nonempty_iff_eq_empty.mp g
    refine Or.inr ⟨Subset.antisymm (h.1 _ b) ?_,e⟩
    intro t ht
    simpa [e] using q.covers ht

omit [DecidableEq C] in
theorem doubled.both (h : H i ⊆ triples S) (g : H j ⊆ triples S)
    (q : doubled (pair H i j) S) :
    ∃ v ∈ S, H i = star S v ∧ H j = star S v := by
  obtain ⟨v,hv,r⟩ := q
  refine ⟨v,hv,?_⟩
  have f : ∀ e, (e ∈ H i ↔ e ∈ star S v) ∧ (e ∈ H j ↔ e ∈ star S v) := by
    intro e
    by_cases a : e ∈ triples S
    · have m := r e a
      simp only [pair,bit] at m
      simp only [star,mem_filter,a,true_and]
      split_ifs at m <;> first | omega | tauto
    · simp [star,a,show e ∉ H i from fun p => a (h p),show e ∉ H j from fun p => a (g p)]
  exact ⟨Finset.ext (fun e => (f e).1),Finset.ext (fun e => (f e).2)⟩

end ColoredF5
