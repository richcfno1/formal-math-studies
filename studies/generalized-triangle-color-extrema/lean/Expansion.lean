import Pairs

/-! Expand triple sums without relying on a finite graph search. -/
namespace ColoredF5
open Finset
variable {V : Type} [DecidableEq V] {a b c d e f : V}

theorem addVertex {S : Finset V} (ha : a ∉ S) (k : ℕ) (w : Weight V) :
    ∑ t ∈ (insert a S).powersetCard (k+1), w t =
      (∑ t ∈ S.powersetCard (k+1), w t) + ∑ t ∈ S.powersetCard k, w (insert a t) := by
  rw [← sum_filter_add_sum_filter_not _ (a ∉ ·)]
  congr 1
  · have p : ((insert a S).powersetCard (k+1)).filter (a ∉ ·) = S.powersetCard (k+1) := by
      ext t
      rw [mem_filter,mem_powersetCard,mem_powersetCard]
      constructor
      · rintro ⟨⟨q,r⟩,h⟩
        exact ⟨fun x hx => (mem_insert.mp (q hx)).resolve_left (fun p => h (p ▸ hx)),r⟩
      · intro h
        exact ⟨⟨h.1.trans (subset_insert _ _),h.2⟩,fun q => ha (h.1 q)⟩
    rw [p]
  · simp only [not_not]
    symm
    apply sum_bij (fun t _ => insert a t)
    · intro t ht
      obtain ⟨x,y⟩ := mem_powersetCard.mp ht
      have aa : a ∉ t := fun h => ha (x h)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_insert _ x,
        by rw [card_insert_of_notMem aa,y]⟩,mem_insert_self ..⟩
    · intro t ht u hu eq
      have at' : a ∉ t := fun h => ha ((mem_powersetCard.mp ht).1 h)
      have au : a ∉ u := fun h => ha ((mem_powersetCard.mp hu).1 h)
      simpa [at',au] using congrArg (fun X : Finset V => X.erase a) eq
    · intro t ht
      obtain ⟨h,x⟩ := mem_filter.mp ht
      obtain ⟨q,r⟩ := mem_powersetCard.mp h
      refine ⟨t.erase a,mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem x,r,Nat.add_sub_cancel]⟩,
        insert_erase x⟩
      simpa [ha] using erase_subset_erase a q
    · intros; rfl

omit [DecidableEq V] in
theorem one_sum (k : ℕ) (w : Weight V) (a : V) :
    ∑ t ∈ ({a} : Finset V).powersetCard (k+2), w t = 0 := by
  have q : ({a} : Finset V).powersetCard (k+2) = ∅ := by
    rw [← card_eq_zero,card_powersetCard,card_singleton]
    exact Nat.choose_eq_zero_of_lt (by omega)
  simp [q]

omit [DecidableEq V] in
theorem singleton_one (w : Weight V) (a : V) :
    ∑ t ∈ ({a} : Finset V).powersetCard 1, w t = w {a} := by
  have eq : ({a} : Finset V).powersetCard 1 = {{a}} := by
    ext t
    rw [mem_powersetCard,mem_singleton]
    exact ⟨fun h => eq_of_subset_of_card_le h.1 (by simp [h.2]),by rintro rfl; simp⟩
  rw [eq,sum_singleton]

theorem mass4 (w : Weight V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) 
    (hbd : b ≠ d) (hcd : c ≠ d) :
    mass w {a,b,c,d} =
      w {a,b,c} + w {a,b,d} + w {a,c,d} + w {b,c,d} := by
  simp [mass,triples,addVertex (k := 0),addVertex (k := 1),addVertex (k := 2),
    one_sum (k := 0),one_sum (k := 1),singleton_one,
    hab,hac,had,hbc,hbd,hcd]
  ring


theorem mass5 (w : Weight V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) 
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) 
    (hce : c ≠ e) (hde : d ≠ e) :
    mass w {a,b,c,d,e} =
      w {a,b,c} + w {a,b,d} + w {a,b,e} + w {a,c,d} + w {a,c,e} + 
      w {a,d,e} + w {b,c,d} + w {b,c,e} + w {b,d,e} + w {c,d,e} := by
  simp [mass,triples,addVertex (k := 0),addVertex (k := 1),addVertex (k := 2),
    one_sum (k := 0),one_sum (k := 1),singleton_one,
    hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
  ring


theorem mass6 (w : Weight V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) 
    (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) 
    (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) 
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    mass w {a,b,c,d,e,f} =
      w {a,b,c} + w {a,b,d} + w {a,b,e} + w {a,b,f} + w {a,c,d} + 
      w {a,c,e} + w {a,c,f} + w {a,d,e} + w {a,d,f} + w {a,e,f} + 
      w {b,c,d} + w {b,c,e} + w {b,c,f} + w {b,d,e} + w {b,d,f} + 
      w {b,e,f} + w {c,d,e} + w {c,d,f} + w {c,e,f} + w {d,e,f} := by
  simp [mass,triples,addVertex (k := 0),addVertex (k := 1),addVertex (k := 2),
    one_sum (k := 0),one_sum (k := 1),singleton_one,
    hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef]
  ring

end ColoredF5
