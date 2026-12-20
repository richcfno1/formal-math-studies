import Generator

namespace Magic

def nullEdge (i : Edge 0) : Cell := Fin.elim0 i.1
def nullVertex (i : Vertex 0) : Cell := Fin.elim0 i.1

def evenEdge (i : Edge 2) : Cell :=
  let tab : Fin 2 → Fin 6 → Cell := ![
    ![(0,0),(1,0),(4,0),(7,0),(11,0),(9,0)],
    ![(2,0),(3,0),(5,0),(8,0),(6,0),(10,0)]]
  tab i.1 i.2
def evenVertex (i : Vertex 2) : Cell :=
  let tab : Fin 2 → Fin 4 → Cell := ![
    ![(2,0),(3,0),(1,0),(6,0)],
    ![(0,0),(7,0),(5,0),(4,0)]]
  tab i.1 i.2

def longEdge (i : Edge 2) : Cell :=
  let tab : Fin 2 → Fin 6 → Cell := ![
    ![(0,0),(1,1),(4,7),(7,11),(11,16),(9,13)],
    ![(2,2),(3,4),(5,9),(8,13),(6,10),(10,15)]]
  tab i.1 i.2
def longVertex (i : Vertex 2) : Cell :=
  let tab : Fin 2 → Fin 4 → Cell := ![
    ![(2,2),(3,3),(1,0),(6,7)],
    ![(0,0),(7,9),(5,7),(4,6)]]
  tab i.1 i.2

def shortEdge (i : Edge 3) : Cell :=
  let tab : Fin 3 → Fin 6 → Cell := ![
    ![(4,6),(1,0),(12,16),(10,13),(6,9),(8,11)],
    ![(3,3),(2,1),(11,15),(10,14),(4,5),(5,8)],
    ![(4,4),(3,2),(12,17),(8,12),(5,7),(7,10)]]
  tab i.1 i.2
def shortVertex (i : Vertex 3) : Cell :=
  let tab : Fin 3 → Fin 4 → Cell := ![
    ![(8,11),(8,10),(7,7),(3,2)],
    ![(4,3),(4,5),(4,4),(2,0)],
    ![(7,8),(5,6),(8,9),(2,1)]]
  tab i.1 i.2

theorem even (q : ℕ) :
    ESuper (2*q) (17*(2*q)+2) ∧ VSuper (2*q) (23*(2*q)+2) := by
  exact generate (a:=evenEdge) (b:=nullEdge) (v:=evenVertex) (w:=nullVertex)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q

theorem odd (q : ℕ) :
    ESuper (2*q+3) (17*(2*q+3)+2) ∧ VSuper (2*q+3) (23*(2*q+3)+2) := by
  exact generate (a:=longEdge) (b:=shortEdge) (v:=longVertex) (w:=shortVertex)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q

theorem both {t : ℕ} (h : 1 < t) : ESuper t (17*t+2) ∧ VSuper t (23*t+2) := by
  by_cases p : t%2=0
  · have a := even (t/2)
    rwa [show 2*(t/2)=t by omega] at a
  have a := odd ((t-3)/2)
  rwa [show 2*((t-3)/2)+3=t by omega] at a

theorem solution : Conjecture2 := fun _ h => ⟨_,(both h).1⟩

theorem completeOdd : OddCopies := fun _ h _ => ⟨_,(both h).2⟩

end Magic
