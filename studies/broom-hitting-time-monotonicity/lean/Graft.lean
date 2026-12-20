import Dirichlet

/-! Two attachments to an arbitrary connected core. The vertices are the
original vertices, one selected leaf and a finite set of remaining leaves. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
variable {W : Type} [Fintype W]

abbrev Join (V W : Type) := V ⊕ Option W
abbrev C (x : V) : Join V W := Sum.inl x
abbrev D : Join V W := Sum.inr none
abbrev L (j : W) : Join V W := Sum.inr (some j)

def link (G : Graph V) (o : V) (b : Bool) : Join V W → Join V W → Prop
  | .inl x, .inl y => y ∈ G.N x
  | .inl x, .inr none | .inr none, .inl x => x=o
  | .inl x, .inr (some _) | .inr (some _), .inl x => b=false ∧ x=o
  | .inr none, .inr (some _) | .inr (some _), .inr none => b=true
  | .inr _, .inr _ => False

def graft (G : Graph V) (o : V) (W : Type) [Fintype W] (b : Bool) : Graph (Join V W) where
  N x := univ.filter (link G o b x)
  symm := by
    rintro (x|(_|j)) (y|(_|k)) h <;> simp [link] at * <;> first | exact G.symm h | exact h
  loop := by
    rintro (x|(_|j)) <;> simp [link,G.loop]

variable {G : Graph V} {o : V} {b : Bool}

@[simp] theorem graft_mem {x y : Join V W} : y ∈ (graft G o W b).N x ↔ link G o b x y := by
  simp [graft]

theorem graft_connected (h : Connected G) (o : V) (W : Type) [Fintype W] (b : Bool) :
    Connected (graft G o W b) := by
  rintro (y|(_|i))
  · obtain ⟨r,z,t⟩ := h y
    refine ⟨Sum.elim r (fun w => r o + if w.isSome then 2 else 1),z,?_⟩
    rintro (x|(_|j)) ne
    · obtain ⟨u,m,d⟩ := t x (by simpa using ne)
      exact ⟨C u,by simp [C,link,m],d⟩
    · exact ⟨C o,by simp [C,link],by simp [C]⟩
    · cases b
      · exact ⟨C o,by simp [C,link],by simp [C]⟩
      · exact ⟨D,by simp [D,link],by simp [D]⟩
  · obtain ⟨r,z,t⟩ := h o
    refine ⟨Sum.elim (fun x => r x+1) (fun w => if w.isSome then 2 else 0),rfl,?_⟩
    rintro (x|(_|j)) ne
    · by_cases q : x=o
      · subst x; exact ⟨D,by simp [D,link],by simp [D]⟩
      obtain ⟨u,m,d⟩ := t x q
      exact ⟨C u,by simp [C,link,m],Nat.succ_lt_succ d⟩
    · contradiction
    · cases b
      · exact ⟨C o,by simp [C,link],by simp [C,z]⟩
      · exact ⟨D,by simp [D,link],by simp [D]⟩
  · obtain ⟨r,z,t⟩ := h o
    let a := if b then 2 else 1
    let v := if b then 1 else 2
    refine ⟨Sum.elim (fun x => r x+a) (fun w =>
      match w with | none => v | some j => if j=i then 0 else 3),by simp,?_⟩
    rintro (x|(_|j)) ne
    · by_cases q : x=o
      · subst x
        cases b
        · exact ⟨L i,by simp [L,link],by simp [L,a]⟩
        · exact ⟨D,by simp [D,link],by simp [D,v,a]⟩
      obtain ⟨u,m,d⟩ := t x q
      exact ⟨C u,by simp [C,link,m],Nat.add_lt_add_right d _⟩
    · cases b
      · exact ⟨C o,by simp [C,link],by simp [C,z,a,v]⟩
      · exact ⟨L i,by simp [L,link],by simp [L,v]⟩
    · have ne' : j ≠ i := by simpa using ne
      cases b
      · exact ⟨C o,by simp [C,link],by simp [C,z,ne',a]⟩
      · exact ⟨D,by simp [D,link],by simp [D,v,ne']⟩

theorem on_set {α : Type} [Fintype α] (T : Finset α) (f : α → ℝ) :
    (∑ z ∈ T, f z) = ∑ z, if z ∈ T then f z else 0 := by
  rw [← sum_filter]
  have eq : univ.filter (fun z => z ∈ T) = T := by ext; simp
  rw [eq]

theorem graft_core (G : Graph V) (o x : V) (b : Bool) (f : Join V W → ℝ) :
    (∑ z ∈ (graft G o W b).N (C x), f z) =
    (∑ z ∈ G.N x, f (C z)) + (if x=o then f D else 0) +
      (if b=false ∧ x=o then ∑ i, f (L i) else 0) := by
  rw [on_set,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [graft_mem]
  simp only [C,D,L,link]
  rw [on_set (G.N x),add_assoc]
  congr 1
  · exact sum_congr rfl fun z _ => by by_cases h : z ∈ G.N x <;> simp [h]
  · by_cases a : b=false ∧ x=o <;> simp [a]; rfl

theorem graft_pivot (G : Graph V) (o : V) (b : Bool) (f : Join V W → ℝ) :
    (∑ z ∈ (graft G o W b).N D, f z) =
    f (C o) + (if b=true then ∑ i, f (L i) else 0) := by
  rw [on_set,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [graft_mem]
  cases b <;> simp [C,L,link] <;> rw [sum_eq_single o] <;> simp_all

theorem graft_leaf (G : Graph V) (o : V) (b : Bool) (f : Join V W → ℝ) (i : W) :
    (∑ z ∈ (graft G o W b).N (L i), f z) = (if b then f D else f (C o)) := by
  rw [on_set,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [graft_mem]
  cases b <;> simp [D,C,link]

end
end Broom
