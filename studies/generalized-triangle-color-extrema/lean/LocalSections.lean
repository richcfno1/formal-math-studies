import Five
import Six

/-! The sharp five- and six-vertex inequalities and averaging by deletion. -/
namespace ColoredF5
open Finset
variable {V : Type} [DecidableEq V] {S : Finset V} {w : Weight V}

theorem Good.on5 (h : Good w) (cS : S.card = 5) :
    mass w S ≤ 12 ∧ (mass w S = 12 → doubled w S) := by
  by_cases hi : 12 ≤ mass w S
  · by_cases re : Repeat w S
    · obtain ⟨T,hT,r⟩ := re
      obtain ⟨t,u⟩ := mem_powersetCard.mp hT
      obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp u
      have card : #(S \ {a,b,c}) = 2 := by rw [card_sdiff_of_subset t,cS,u]
      obtain ⟨d,e,hde,q⟩ := card_eq_two.mp card
      have dis : ∀ x ∈ ({a,b,c} : Finset V), ∀ y ∈ S \ {a,b,c}, x ≠ y :=
        fun _ hx _ hy e => (mem_sdiff.mp hy).2 (e ▸ hx)
      rw [q] at dis
      have eq : ({a,b,c,d,e} : Finset V) = S := by
        have eS := union_sdiff_of_subset t
        rw [q] at eS
        exact Eq.trans (by ext; simp only [mem_insert,mem_singleton,mem_union,or_assoc]) eS
      rw [← eq] at hi ⊢
      have v := h.fixed5
        hab hac (dis a (by simp) d (by simp))
        (dis a (by simp) e (by simp))
        hbc (dis b (by simp) d (by simp))
        (dis b (by simp) e (by simp))
        (dis c (by simp) d (by simp))
        (dis c (by simp) e (by simp))
        hde r hi
      exact ⟨v.1.le,fun _ => v.2⟩
    · have y := h.light re
      rw [cS,show Nat.choose 5 3 = 10 by decide] at y
      omega
  · exact ⟨by omega,fun eq => by omega⟩


theorem Good.on6 (h : Good w) (cS : S.card = 6) :
    mass w S ≤ 20 ∧ (mass w S = 20 → doubled w S ∨ plain w S) := by
  by_cases hi : 20 ≤ mass w S
  · by_cases re : Repeat w S
    · obtain ⟨T,hT,r⟩ := re
      obtain ⟨t,u⟩ := mem_powersetCard.mp hT
      obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp u
      have card : #(S \ {a,b,c}) = 3 := by rw [card_sdiff_of_subset t,cS,u]
      obtain ⟨d,e,f,hde,hdf,hef,q⟩ := card_eq_three.mp card
      have dis : ∀ x ∈ ({a,b,c} : Finset V), ∀ y ∈ S \ {a,b,c}, x ≠ y :=
        fun _ hx _ hy e => (mem_sdiff.mp hy).2 (e ▸ hx)
      rw [q] at dis
      have eq : ({a,b,c,d,e,f} : Finset V) = S := by
        have eS := union_sdiff_of_subset t
        rw [q] at eS
        exact Eq.trans (by ext; simp only [mem_insert,mem_singleton,mem_union,or_assoc]) eS
      rw [← eq] at hi ⊢
      have v := h.fixed6
        hab hac (dis a (by simp) d (by simp))
        (dis a (by simp) e (by simp))
        (dis a (by simp) f (by simp))
        hbc (dis b (by simp) d (by simp))
        (dis b (by simp) e (by simp))
        (dis b (by simp) f (by simp))
        (dis c (by simp) d (by simp))
        (dis c (by simp) e (by simp))
        (dis c (by simp) f (by simp))
        hde hdf hef r hi
      exact ⟨v.1.le,fun _ => Or.inl v.2⟩
    · have y := h.light re
      rw [cS,show Nat.choose 6 3 = 20 by decide] at y
      exact ⟨y.1,fun e => Or.inr (y.2 e)⟩
  · exact ⟨by omega,fun eq => by omega⟩


theorem sections (w : Weight V) (S : Finset V) :
    ∑ x ∈ S, mass w (S.erase x) = (S.card-3)*mass w S := by
  simp only [mass,erase_triples,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl ?_
  intro e he
  obtain ⟨p,q⟩ := mem_powersetCard.mp he
  rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,card_sdiff_of_subset p,q,nsmul_eq_mul,
    Nat.cast_id]

omit [DecidableEq V] in
theorem unit_mass (S : Finset V) : mass (fun _ => 1) S = S.card.choose 3 := by
  simp [mass,triples]

theorem choose_sections (S : Finset V) :
    S.card * (S.card-1).choose 3 = (S.card-3)*S.card.choose 3 := by
  have a := sections (fun _ => 1) S
  rw [unit_mass,sum_eq_card_nsmul (b := (S.card-1).choose 3) (fun x hx => by
    rw [unit_mass,card_erase_of_mem hx]),nsmul_eq_mul,Nat.cast_id] at a
  exact a

end ColoredF5
