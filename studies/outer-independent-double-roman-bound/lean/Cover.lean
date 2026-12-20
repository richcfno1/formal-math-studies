import Definition

namespace Roman

open scoped Classical

variable {V : Type} {x y : V}

def Covers (F : Finset (Sym2 V)) (R : Finset V) : Prop :=
  ∀ u v : V, s(u,v) ∈ F → u ∈ R ∨ v ∈ R

theorem addPoint {F : Finset (Sym2 V)} {R : Finset V} (h : Covers (F.erase s(x,y)) R) :
    Covers F (insert x R) := by
  intro u v a
  by_cases e : s(u,v)=s(x,y)
  · rcases Sym2.eq_iff.mp e with ⟨rfl,_⟩|⟨_,rfl⟩ <;> simp
  exact (h u v (Finset.mem_erase.mpr ⟨e,a⟩)).imp
    (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)

theorem insertCost (p : V → ℕ) (x : V) (R : Finset V) :
    ∑ v ∈ insert x R, p v ≤ p x+∑ v ∈ R, p v := by
  by_cases h : x ∈ R
  · simp [h]
  exact (Finset.sum_insert h).le

theorem matchingStep {F : Finset (Sym2 V)} (A : Finset V) (p : V → ℕ) (m : s(x,y) ∈ F)
    (l : p x ≤ p y) (n : x ≠ y) (a : x ∈ A) (b : y ∈ A)
    (h : ∃ R, Covers (F.erase s(x,y)) R ∧
      2*(∑ v ∈ R, p v) ≤ 2*(F.erase s(x,y)).card+
        ∑ v ∈ (A.erase x).erase y, (p v-1)) :
    ∃ R, Covers F R ∧ 2*(∑ v ∈ R, p v) ≤ 2*F.card+∑ v ∈ A, (p v-1) := by
  obtain ⟨R,g,f⟩ := h
  refine ⟨insert x R,addPoint g,?_⟩
  have t := Finset.sum_erase_add A (fun v => p v-1) a
  have w := Finset.sum_erase_add (A.erase x) (fun v => p v-1)
    (Finset.mem_erase.mpr ⟨n.symm,b⟩)
  have d := Finset.card_erase_add_one m
  have := insertCost p x R
  omega

theorem cover (F : Finset (Sym2 V)) (A : Finset V) (p : V → ℕ) (t : ∀ v, p v ≤ 2)
    (q : ∀ u v : V, s(u,v) ∈ F → u ≠ v ∧ u ∈ A ∧ v ∈ A) :
    ∃ R, Covers F R ∧ 2*(∑ v ∈ R, p v) ≤ 2*F.card+∑ v ∈ A, (p v-1) := by
  by_cases h : ∃ x y z, y ≠ z ∧ s(x,y) ∈ F ∧ s(x,z) ∈ F
  · obtain ⟨x,y,z,u,a,b⟩ := h
    have d : s(x,z) ∈ F.erase s(x,y) := by
      rw [Finset.mem_erase,ne_eq,Sym2.eq_iff]
      exact ⟨by aesop,b⟩
    obtain ⟨R,g,f⟩ := cover ((F.erase s(x,y)).erase s(x,z)) A p t
      (fun i j h => q i j ((Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2))
    refine ⟨insert x R,by simpa using addPoint (addPoint g),?_⟩
    have := Finset.card_erase_add_one d
    have := Finset.card_erase_add_one a
    have := insertCost p x R
    have := t x
    omega
  by_cases e : F=∅
  · exact ⟨∅,by simp [Covers,e],by simp⟩
  obtain ⟨w,b⟩ := Finset.ne_empty_iff_nonempty.mp e
  obtain ⟨x,y,rfl⟩ := (show ∃ x y, w=s(x,y) by induction w using Sym2.inductionOn; exact ⟨_,_,rfl⟩)
  have step (i j : V) (a : s(i,j) ∈ F) (k : p i ≤ p j) :
      ∃ R, Covers F R ∧ 2*(∑ v ∈ R, p v) ≤ 2*F.card+∑ v ∈ A, (p v-1) := by
    obtain ⟨z,c,d⟩ := q i j a
    apply matchingStep A p a k z c d
    apply cover _ _ _ t
    intro u v m
    obtain ⟨neq,g⟩ := Finset.mem_erase.mp m
    obtain ⟨f,gu,gv⟩ := q u v g
    have off (o r l m : V) (p1 : s(o,r) ∈ F) (p2 : s(l,m) ∈ F)
        (n : s(o,r) ≠ s(l,m)) : o ≠ l := by
      rintro rfl
      exact h ⟨o,r,m,fun b => n (by rw [b]),p1,p2⟩
    simp only [Finset.mem_erase]
    exact ⟨f,⟨off u v j i g (Sym2.eq_swap ▸ a) (by rw [Sym2.eq_swap (a:=j)]; exact neq),
      off u v i j g a neq,gu⟩,
      ⟨off v u j i (Sym2.eq_swap ▸ g) (Sym2.eq_swap ▸ a)
        (by rw [Sym2.eq_swap (a:=v),Sym2.eq_swap (a:=j)]; exact neq),
      off v u i j (Sym2.eq_swap ▸ g) a (by rw [Sym2.eq_swap (a:=v)]; exact neq),gv⟩⟩
  rcases le_total (p x) (p y) with z|z
  · exact step x y b z
  exact step y x (Sym2.eq_swap ▸ b) z
termination_by F.card
decreasing_by
  · have := Finset.card_erase_add_one d
    have := Finset.card_erase_add_one a
    omega
  exact Finset.card_erase_lt_of_mem a

end Roman
