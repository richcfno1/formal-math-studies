import Ideal

namespace Singleton

def point (a b : Ink) : ℕ := if a=0 then 0 else if b=a then 1 else 0

def path (a b : Ink) : ℕ := if a=0 then 0 else if b=a ∨ b=0 then 1 else 0

def hits (u v : Row) := point (u 0) (v 0)+
  point (u 1) (v 1)+
  point (u 2) (v 2)+
  point (u 3) (v 3)+
  point (u 4) (v 4)+
  point (u 5) (v 5)

def possible (u v : Row) := path (u 0) (v 0)+
  path (u 1) (v 1)+
  path (u 2) (v 2)+
  path (u 3) (v 3)+
  path (u 4) (v 4)+
  path (u 5) (v 5)

variable {u v w : Row} {i j : ℤ} {s t : Bool}

theorem hit_bound : hits u v ≤ total v ∧ (hits u v=total v → fits v u) := by
  have z (j : Fin 6) : point (u j) (v j) ≤ mass (v j) ∧
      (point (u j) (v j)=mass (v j) → v j ≠ 0 → u j=v j) := by
    have H : ∀ a b, point a b ≤ mass b ∧ (point a b=mass b → b ≠ 0 → a=b) := by
      decide +kernel
    exact H _ _
  have A0 := z 0
  have A1 := z 1
  have A2 := z 2
  have A3 := z 3
  have A4 := z 4
  have A5 := z 5
  unfold total hits
  refine ⟨by omega,?_⟩
  intro eq j
  fin_cases j
  · exact A0.2 (by omega)
  · exact A1.2 (by omega)
  · exact A2.2 (by omega)
  · exact A3.2 (by omega)
  · exact A4.2 (by omega)
  · exact A5.2 (by omega)

theorem full (h : fits u v) : hits u v=total u := by
  have z (i) : point (u i) (v i)=mass (u i) := by
    by_cases s : u i=0
    · simp [point,mass,s]
    simp [point,mass,s,h i s]
  simp [hits,total,z]

theorem simultaneous : hits u v + hits w v ≤ total v + hits u w := by
  have z (j : Fin 6) :
      point (u j) (v j)+point (w j) (v j) ≤ mass (v j)+point (u j) (w j) := by
    have H : ∀ a b c, point a b+point c b ≤ mass b+point a c := by decide +kernel
    exact H _ _ _
  have := z 0
  have := z 1
  have := z 2
  have := z 3
  have := z 4
  have := z 5
  unfold total hits
  omega

theorem limit (h : fits w v) : hits u v ≤ possible u w := by
  have z (j : Fin 6) : point (u j) (v j) ≤ path (u j) (w j) := by
    have H : ∀ a b c, (c ≠ 0 → b=c) → point a b ≤ path a c := by decide +kernel
    exact H _ _ _ (h j)
  have := z 0
  have := z 1
  have := z 2
  have := z 3
  have := z 4
  have := z 5
  unfold hits possible
  omega

theorem separate :
    (hits (tile s i).x (tile t j).x ≤ 1 ∧
     (2 ≤ possible (tile s i).x (tile t j).x → hits (tile s i).x (tile t j).x=0)) ∨
      (s=t ∧ i%6=j%6) := by
  have H : ∀ a b x y,
      (hits (phase a x).x (phase b y).x ≤ 1 ∧
       (2 ≤ possible (phase a x).x (phase b y).x → hits (phase a x).x (phase b y).x=0)) ∨
        (a=b ∧ x=y) := by decide +kernel
  rcases H s t (idx i) (idx j) with h|⟨e,l⟩
  · exact Or.inl h
  have := congrIdx i
  rw [l] at this
  exact Or.inr ⟨e,this.symm.trans (congrIdx j)⟩

theorem strongWeak (x : fits (tile t j).x v) (h : 2 ≤ hits (tile s i).x v)
    (a : total v+3 < hits (tile s i).x v+6) : s=t ∧ i%6=j%6 := by
  rcases separate (s:=s) (i:=i) (t:=t) (j:=j) with ⟨_,q⟩|p
  · have w := q (h.trans (limit x))
    have b := simultaneous (u:=(tile s i).x) (v:=v) (w:=(tile t j).x)
    rw [full x,sizeX,w] at b
    omega
  exact p

theorem strongStrong (x : fits (tile t j).x v) (y : fits (tile s i).x v)
    (a : total v ≤ 5) : s=t ∧ i%6=j%6 := by
  have H := (full y).trans (sizeX _ _)
  exact strongWeak x (by omega) (by omega)

theorem weakWeak {c : Col} (hc : inside c) (p : cost c=6)
    (x : 2 ≤ hits (tile s i).x c.x) (y : 2 ≤ hits (tile t j).x c.x) :
    s=t ∧ i%6=j%6 ∧ fits c.x (tile s i).x := by
  have a := inside_bound hc
  unfold cost at p
  have b := hit_bound (u:=(tile s i).x) (v:=c.x)
  by_cases e : total c.x=3
  · obtain ⟨d,z,u⟩ := perfect hc e (by unfold cost; omega)
    subst c
    have r : fits (tile d z).x (tile d z).x := fun _ _ => rfl
    obtain ⟨rfl,o⟩ := strongWeak r x (by omega)
    obtain ⟨rfl,n⟩ := strongWeak r y (by omega)
    refine ⟨rfl,by omega,?_⟩
    rw [sameTile (i:=i) o]
    exact r
  rcases separate (s:=s) (i:=i) (t:=t) (j:=j) with ⟨q,_⟩|⟨q,l⟩
  · have z := simultaneous (u:=(tile s i).x) (v:=c.x) (w:=(tile t j).x)
    omega
  exact ⟨q,l,b.2 (by omega)⟩

end Singleton
