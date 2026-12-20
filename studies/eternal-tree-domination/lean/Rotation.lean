import Guards

namespace Guards

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k r : ℕ}

theorem bridge (h : G.Connected) (x y : V) (d : G.dist x y ≤ k+r) :
    ∃ z, G.dist x z ≤ k ∧ G.dist z y ≤ r := by
  by_cases e : G.dist x y ≤ k
  · exact ⟨y,e,by simp⟩
  obtain ⟨z,p,q⟩ := cut h k (le_of_not_ge e)
  exact ⟨z,p.le,by omega⟩

theorem prepare (h : G.Connected) (x : V) (l : List V)
    (a : ∀ y, l.head?=some y → G.dist x y ≤ k+r) :
    ∃ z, G.dist x z ≤ k ∧ ∀ y, l.head?=some y → G.dist z y ≤ r := by
  cases l with
  | nil => exact ⟨x,by simp,by simp⟩
  | cons y l =>
    obtain ⟨z,b,c⟩ := bridge h x y (a y rfl)
    exact ⟨z,b,by simp [c]⟩

theorem rotation (h : G.Connected) (d : ∀ x y, G.dist x y ≤ 3*k)
    (l : List V) (p : Post V 3) (i j t : Fin 3) (e : i≠j) (f : j≠t) (g : t≠i)
    (a : ∀ y, l.head?=some y → G.dist (p i) y ≤ k)
    (b : ∀ y, l.tail.head?=some y → G.dist (p j) y ≤ 2*k) : Served G k p l := by
  induction l generalizing p i j t with
  | nil => exact trivial
  | cons x l ih =>
    obtain ⟨u,b₁,b₂⟩ := prepare (k:=k) (r:=k) h (p j) l (by
      intro y hy
      have := b y hy
      omega)
    obtain ⟨v,c₁,c₂⟩ := prepare (k:=k) (r:=2*k) h (p t) l.tail (by
      intro y _
      have := d (p t) y
      omega)
    let q (z : Fin 3) := if z=i then x else if z=j then u else v
    have qi : q i=x := by simp [q]
    have qj : q j=u := by simp [q,Ne.symm e]
    have qt : q t=v := by simp [q,g,Ne.symm f]
    refine ⟨q,?_,⟨i,qi⟩,ih q j t i f g e (by rw [qj]; exact b₂) (by rw [qt]; exact c₂)⟩
    intro z
    rcases (show z=i ∨ z=j ∨ z=t by omega) with rfl|rfl|rfl
    · rw [qi]
      exact a x rfl
    · rw [qj]
      exact b₁
    · rw [qt]
      exact c₁

theorem three (h : G.Connected) (d : ∀ x y, G.dist x y ≤ 3*k)
    (p : Post V 3) (a : Covers G k p) (b : ∀ i y, G.dist (p i) y ≤ 2*k) :
    Schedule G k 3 := by
  refine ⟨p,?_⟩
  rintro (_|⟨x,l⟩)
  · exact trivial
  obtain ⟨i,t⟩ := a x
  obtain ⟨j,z,e,f,g⟩ := (show ∃ j z : Fin 3, i≠j ∧ j≠z ∧ z≠i by
    by_cases m : i=0
    · exact ⟨1,2,by omega,by omega,by omega⟩
    by_cases u : i=1
    · exact ⟨0,2,by omega,by omega,by omega⟩
    exact ⟨0,1,by omega,by omega,by omega⟩)
  exact rotation h d (x::l) p i j z e f g (by simp [t]) (fun y _ => b j y)

end Guards
