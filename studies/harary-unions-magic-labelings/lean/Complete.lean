import Lift

namespace Magic.Harary

theorem source {t : ℕ} (h : 1 < t) :
    ∃ (x : Edge t → ℕ) (y : Vertex t → ℕ), Rank (6*t) x ∧ Rank (4*t) y ∧ SumRule x y := by
  have L {r : ℕ} {a : Edge 2 → Cell} {b : Edge r → Cell}
      {v : Vertex 2 → Cell} {w : Vertex r → Cell}
      (E : Plan a b (6*2) (6*r)) (V : Plan v w (4*2) (4*r))
      (A : Incident a v r true) (B : Incident b w r false) (q : ℕ) :
      ∃ x y, Rank (6*(2*q+r)) x ∧ Rank (4*(2*q+r)) y ∧ SumRule (t:=2*q+r) x y :=
    ⟨_,_,fillRank E flipEdge q,fillRank V forward q,sumProof A B q⟩
  by_cases p : t%2=0
  · have a := L (a:=evenEdge) (b:=nullEdge) (v:=evenVertex) (w:=nullVertex)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (t/2)
    rwa [show 2*(t/2)+0=t by omega] at a
  have a := L (a:=longEdge) (b:=shortEdge) (v:=longVertex) (w:=shortVertex)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ((t-3)/2)
  rwa [show 2*((t-3)/2)+3=t by omega] at a

theorem allOdd {t k : ℕ} (a : 2 ≤ t) (b : k%2=1) :
    EdgeFirst t (2*k) (17*(t*k)+2) := by
  obtain ⟨x,y,h,g,s⟩ := source a
  have ve : Fintype.card (V t (2*k))=4*t*k := by simp [V]; ring
  have xe : Fintype.card (E t (2*k))=6*t*k := by simp [E]; ring
  have e := expand h (ee b)
  have v := expand g (ev b)
  obtain ⟨u,d⟩ := rank_shift xe e 0
  obtain ⟨f,l⟩ := rank_reflect ve v (6*t*k)
  obtain ⟨p,q⟩ := join f u l d (Or.inr ⟨rfl,rfl⟩)
  rw [show 4*t*k+6*t*k=5*(2*k)*t by ring] at q
  have z : 3*(2*k)*t=6*t*k := by ring
  refine ⟨_,_,⟨p,q,?_⟩,?_⟩
  · intro i j
    have w := transferred s i j
    have r := v.1 (i,j)
    rw [show 6*t*k=6*(t*k) by ring,show 4*t*k=4*(t*k) by ring]
    rw [show 4*t*k=4*(t*k) by ring] at r
    omega
  rwa [z]

theorem resolved : Conjecture1 := by
  intro n t h p a
  exact ⟨2*(n/4),_,by omega,allOdd a (by omega)⟩

end Magic.Harary
