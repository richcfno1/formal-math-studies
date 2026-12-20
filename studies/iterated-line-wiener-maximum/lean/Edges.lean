import Metric

/-! Exact metric transfer between a graph and its line graph. -/
namespace Ratio
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G H : Graph V} {x y : V} {e f : Finset V} {n : ℕ}

theorem Edge.live (a : Edge G e) (p : x ∈ e) : G.active x := by
  obtain ⟨u,v,h,rfl⟩ := a
  simp only [mem_insert,mem_singleton] at p
  rcases p with rfl | rfl
  · exact G.live h
  · exact G.live (G.symm h)

theorem Edge.contains (a : Edge G e) : ∃ x, x ∈ e := by
  obtain ⟨x,y,_,rfl⟩ := a
  exact ⟨x,by simp⟩

theorem Edge.within (a : Edge G e) (p : x ∈ e) (q : y ∈ e) :
    x = y ∨ G.adj x y := by
  obtain ⟨u,v,h,rfl⟩ := a
  simp only [mem_insert,mem_singleton] at p q
  rcases p with rfl | rfl <;> rcases q with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr h
  · exact Or.inr (G.symm h)
  · exact Or.inl rfl

theorem common (a : Edge G e) (b : Edge G f) (p : x ∈ e) (q : x ∈ f) :
    ∃ r, Walk (line G) e f r ∧ r ≤ 1 := by
  by_cases he : e = f
  · subst f; exact ⟨0,.refl e,by decide⟩
  · exact ⟨1,.one ⟨a,b,he,x,p,q⟩,le_rfl⟩

theorem Walk.lift (w : Walk G x y n) (a : Edge G e) (b : Edge G f)
    (p : x ∈ e) (q : y ∈ f) :
    ∃ r, Walk (line G) e f r ∧ r ≤ n+1 := by
  induction w generalizing e with
  | refl => exact common a b p q
  | @cons u v z k arc _ ih =>
    have g : Edge G {u,v} := ⟨u,v,arc,rfl⟩
    obtain ⟨r,w1,c1⟩ := common a g p (by simp)
    obtain ⟨s,w2,c2⟩ := ih g (by simp) q
    exact ⟨r+s,w1.append w2,by omega⟩

theorem Connected.line (s : Connected G) : Connected (Ratio.line G) := by
  intro e f he hf
  change Edge G e at he
  change Edge G f at hf
  obtain ⟨x,hx⟩ := he.contains
  obtain ⟨y,hy⟩ := hf.contains
  obtain ⟨_,w,_⟩ := (s x y (he.live hx) (hf.live hy)).shortest.lift he hf hx hy
  exact w.reach

theorem line_upper (s : Connected G) (a : Edge G e) (b : Edge G f)
    (p : x ∈ e) (q : y ∈ f) : d (line G) e f ≤ d G x y + 1 := by
  obtain ⟨_,w,h⟩ := (s x y (a.live p) (b.live q)).shortest.lift a b p q
  exact le_trans w.bound h

theorem line_any (s : Connected G) (p : x ∈ e) (q : y ∈ f) :
    d (line G) e f ≤ d G x y + 1 := by
  by_cases a : (line G).active e
  · by_cases b : (line G).active f
    · exact line_upper s a b p q
    · rw [d_symm,d_absent b]
      omega
  · rw [d_absent a]
    omega

theorem Walk.lower (w : Walk (line G) e f n) (s : Connected G) (ne : e ≠ f) :
    ∃ x ∈ e, ∃ y ∈ f, d G x y + 1 ≤ n := by
  induction w with
  | refl => contradiction
  | @cons a b c k arc tail ih =>
    obtain ⟨_,be,_,u,hu,ub⟩ := arc
    by_cases same : b = c
    · subst c
      exact ⟨u,hu,u,ub,by rw [d_self];omega⟩
    obtain ⟨v,vb,y,hy,bd⟩ := ih same
    rcases be.within ub vb with e | t
    · subst v; exact ⟨u,hu,y,hy,by omega⟩
    · refine ⟨u,hu,y,hy,?_⟩
      have reach : Reach G v y := by
        have live : ∀ {g r}, Walk (line G) b g r → b ≠ g → Edge G g := by
          intro g r w e
          have w' := w.reverse
          cases w' with
          | refl => contradiction
          | cons a _ => exact a.1
        exact s v y (be.live vb) ((live tail same).live hy)
      have l := (Walk.cons t reach.shortest).bound
      omega

theorem endpoint_min (s : Connected G) (a : Edge G e) (b : Edge G f) (ne : e ≠ f) :
    ∃ x ∈ e, ∃ y ∈ f, d (line G) e f = d G x y + 1 := by
  obtain ⟨x,hx,y,hy,lo⟩ := (s.line e f a b).shortest.lower s ne
  exact ⟨x,hx,y,hy,le_antisymm (line_upper s a b hx hy) lo⟩

def Sub (G H : Graph V) : Prop := ∀ x y, G.adj x y → H.adj x y

theorem Sub.edge (b : Sub G H) (a : Edge G e) : Edge H e := by
  obtain ⟨x,y,xy,rfl⟩ := a
  exact ⟨x,y,b x y xy,rfl⟩

theorem Sub.line (b : Sub G H) : Sub (Ratio.line G) (Ratio.line H) := by
  rintro e f ⟨a,c,rest⟩
  exact ⟨b.edge a,b.edge c,rest⟩

theorem Sub.top (G : Graph V) : Sub G (complete V) := fun _ _ e => G.ne e

end
end Ratio
