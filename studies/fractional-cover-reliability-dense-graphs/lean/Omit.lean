import Structure

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {E : Finset (Sym2 V)}

def keep (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u,v) ∉ E
  symm := ⟨fun u v h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨by simp⟩

def proper (E : Finset (Sym2 V)) := ∀ x, s(x,x) ∉ E

def spare (E : Finset (Sym2 V)) (z : V) := ∀ y, s(z,y) ∉ E

def spokes (x : V) (S : Finset V) := S.image (fun y => s(x,y))

theorem missing {x y : V} (h : proper E) : (keep E)ᶜ.Adj x y ↔ s(x,y) ∈ E := by
  by_cases z : x=y
  · subst x; simp [h y]
  simp [keep,z]

theorem connected {z : V} (h : spare E z) : (keep E).Connected := by
  refine (keep E).connected_iff_exists_forall_reachable.mpr ⟨z,fun y => ?_⟩
  by_cases e : z=y
  · subst y; exact .rfl
  exact Adj.reachable (show (keep E).Adj z y from ⟨e,h y⟩)

theorem addProper {x y : V} (h : proper E) (p : x ≠ y) : proper (insert s(x,y) E) := by
  intro v
  simp only [Finset.mem_insert,Sym2.eq_iff,h v]
  grind

theorem addSpare {x y z : V} (h : spare E z) (p : z ≠ x) (q : z ≠ y) :
    spare (insert s(x,y) E) z := by
  intro v
  simp [h v,p,q]

theorem spokeCount (x : V) (S : Finset V) : (spokes x S).card = S.card := by
  apply Finset.card_image_of_injective
  intro u v h
  simp only [Sym2.eq_iff] at h
  grind

theorem spokeProper {x : V} {S : Finset V} (h : x ∉ S) : proper (spokes x S) := by
  intro v p
  obtain ⟨w,a,b⟩ := Finset.mem_image.mp p
  simp only [Sym2.eq_iff] at b
  grind

theorem spokeSpare {x z : V} {S : Finset V} (a : z ≠ x) (b : z ∉ S) :
    spare (spokes x S) z := by
  intro v p
  obtain ⟨w,e,l⟩ := Finset.mem_image.mp p
  simp only [Sym2.eq_iff] at l
  grind

theorem spokeCenter (x : V) (S : Finset V) (h : x ∉ S) :
    Center (keep (spokes x S)) x := by
  intro u v e
  obtain ⟨w,_,l⟩ := Finset.mem_image.mp ((missing (spokeProper h)).mp e)
  simp only [Sym2.eq_iff] at l
  grind

theorem offSpokes {x b c : V} {S : Finset V} (a : x ≠ b) (h : x ≠ c) :
    s(b,c) ∉ spokes x S := by
  intro p
  obtain ⟨_,_,l⟩ := Finset.mem_image.mp p
  simp [a,h] at l

theorem triangle {x b c : V} {S : Finset V} (h : x ∉ S) (p : b ∈ S) (q : c ∈ S)
    (d : b ≠ c) : Triple (keep (insert s(b,c) (spokes x S))) := by
  have a := addProper (spokeProper h) d
  refine ⟨x,b,c,(missing a).mpr ?_,(missing a).mpr ?_,(missing a).mpr ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,p,rfl⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c,q,rfl⟩)
  simp

theorem missingEdges [Fintype V] (h : proper E) : (keep E)ᶜ.edgeFinset=E := by
  ext ⟨⟨u,v⟩⟩
  simpa using (missing (x:=u) (y:=v) h)

theorem inClass [Fintype V] {z : V} (h : proper E) (p : spare E z) {t : ℕ} (u : E.card=t) :
    Class (keep E) ((Fintype.card V).choose 2 - t) := by
  refine ⟨connected p,?_⟩
  have c := complement (keep E)
  rw [missingEdges h,u] at c
  omega

end
end FRel
