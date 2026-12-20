import Stars

/-! Extract a monochromatic layer of prescribed shape and subtract its
two component counts from the corresponding bins. -/
namespace Galaxy
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {side col : V → Bool} {E F S : Finset V} {a b c d u v : ℕ}

def bin (side col : V → Bool) (S : Finset V) (i p : Bool) :=
  piece side (piece col S i) p

def Counts (side col : V → Bool) (S : Finset V) (a b c d : ℕ) :=
  #(bin side col S false false) = a ∧ #(bin side col S false true) = b ∧
  #(bin side col S true false) = c ∧ #(bin side col S true true) = d

theorem Counts.size (h : Counts side col S a b c d) : #S = a+b+c+d := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  have x := piece_sum side (piece col S false) false
  have y := piece_sum side (piece col S true) false
  have z := piece_sum col S false
  simp only [bin,Bool.not_false] at *
  omega

theorem mem_bin {x : V} {i p : Bool} :
    x ∈ bin side col S i p ↔ x ∈ S ∧ col x = i ∧ side x = p := by
  simp [bin,piece,and_assoc]

theorem reduce (side col : V → Bool) (h : E ⊆ S) (i p : Bool) :
    #(bin side col (S \ E) i p) + #(bin side col E i p) = #(bin side col S i p) := by
  have e : bin side col E i p ⊆ bin side col S i p := by
    intro x hx
    obtain ⟨t,r⟩ := mem_bin.mp hx
    exact mem_bin.mpr ⟨h t,r⟩
  have x : bin side col (S \ E) i p = bin side col S i p \ bin side col E i p := by
    ext y
    simp only [mem_bin,mem_sdiff]
    tauto
  rw [x,card_sdiff_of_subset e,Nat.sub_add_cancel (card_le_card e)]

theorem choose_layer (i p : Bool) (r : u ≤ #(bin side col S i p))
    (s : v ≤ #(bin side col S i (!p))) :
    ∃ E ⊆ S, Mono col E ∧ Shape side E u v ∧
      ∀ j t : Bool, #(bin side col (S \ E) j t) +
        (if j = i then if t = p then u else v else 0) = #(bin side col S j t) := by
  obtain ⟨A,ha,ea⟩ := exists_subset_card_eq r
  obtain ⟨B,hb,eb⟩ := exists_subset_card_eq s
  have left := fun x hx => mem_bin.mp (ha (show x ∈ A from hx))
  have right := fun x hx => mem_bin.mp (hb (show x ∈ B from hx))
  have sub : A ∪ B ⊆ S := union_subset (fun x hx => (left x hx).1) (fun x hx => (right x hx).1)
  have m : ∀ x ∈ A ∪ B, col x = i := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (left x hx).2.1
    · exact (right x hx).2.1
  have first : piece side (A ∪ B) p = A := by
    ext x
    rw [piece,mem_filter,mem_union]
    constructor
    · rintro ⟨a|b,e⟩
      · exact a
      · have z := (right x b).2.2
        simp [e] at z
    · exact fun a => ⟨Or.inl a,(left x a).2.2⟩
  have second : piece side (A ∪ B) (!p) = B := by
    ext x
    rw [piece,mem_filter,mem_union]
    constructor
    · rintro ⟨a|b,e⟩
      · have z := (left x a).2.2
        simp [e] at z
      · exact b
    · exact fun b => ⟨Or.inr b,(right x b).2.2⟩
  refine ⟨_,sub,⟨i,m⟩,⟨p,by rw [first,ea],by rw [second,eb]⟩,?_⟩
  intro j t
  rw [← reduce side col sub j t]
  congr 1
  by_cases eq : j = i
  · subst j
    have k : piece col (A ∪ B) i = A ∪ B := filter_true_of_mem m
    rw [ite_eq_left rfl,bin,k]
    by_cases c : t = p
    · rw [ite_eq_left c,c,first,ea]
    · have d : t = !p := by cases t <;> cases p <;> simp_all
      rw [ite_eq_right c,d,second,eb]
  · rw [ite_eq_right eq]
    symm
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a,b,_⟩ := mem_bin.mp hx
    exact eq (b.symm.trans (m x a))

end
end Galaxy
