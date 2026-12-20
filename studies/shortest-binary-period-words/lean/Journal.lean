import Classify
namespace Borders

/-- A factor a x a x a, allowing the length k of x to be zero. -/
def HasOverlap (w : Word) (n : Nat) :=
  ∃ i k, i+2*k+3≤n ∧ w i=w (i+k+1) ∧ w (i+k+1)=w (i+2*k+2) ∧
    ∀ j<k, w (i+1+j)=w (i+k+2+j)

theorem free_iff (w : Word) (n : Nat) : Free w n ↔ ¬HasOverlap w n := by
  constructor
  · rintro g ⟨i,k,z,a,b,r⟩
    apply g i (k+1) (by omega) (by omega)
    intro j hj
    by_cases t : j=0
    · rw [t,Nat.add_zero,Nat.add_zero,← Nat.add_assoc]
      exact a
    by_cases u : j=k+1
    · rw [u,show i+(k+1)+(k+1)=i+2*k+2 by omega,←Nat.add_assoc]
      exact b
    have e := r (j-1) (by omega)
    rw [show i+1+(j-1)=i+j by omega,show i+k+2+(j-1)=i+(k+1)+j by omega] at e
    exact e
  · intro g i d hd lim copy
    apply g
    refine ⟨i,d-1,by omega,?_,?_,?_⟩
    · rw [show i+(d-1)+1=i+d by omega]
      exact copy 0 (by omega)
    · rw [show i+(d-1)+1=i+d by omega,show i+2*(d-1)+2=i+d+d by omega]
      exact copy d (by omega)
    · intro j hj
      rw [show i+1+j=i+(j+1) by omega,show i+(d-1)+2+j=i+d+(j+1) by omega]
      exact copy _ (by omega)

def article (p : Nat) := A (p-3)
def lengthAt (p : Nat) := size (p-3)

theorem article_rec (p : Nat) (h : 3≤p) :
    article (p+1) = gamma (article p) ∧ lengthAt (p+1) = 4*lengthAt p-2 := by
  unfold article lengthAt
  rw [show p+1-3=p-3+1 by omega,A,size]
  exact ⟨rfl,rfl⟩

/-- The two letters dropped from the square of the morphism are
the common initial and final letter of the input. -/
theorem trims (p : Nat) :
    let v := article p
    let n := lengthAt p
    v 0=v (n-1) ∧ mu (mu v) 0=v 0 ∧ mu (mu v) (4*n-1)=v 0 := by
  dsimp only [article,lengthAt]
  have e := (construction (p-3)).2.1
  have := size_min (p-3)
  refine ⟨e,rfl,?_⟩
  rw [mu,ite_eq_right (by omega),mu,ite_eq_right (by omega),Bool.not_not,
    show (4*size (p-3)-1)/2/2=size (p-3)-1 by omega,←e]

def Claim (p : Nat) :=
  ¬HasOverlap (article p) (lengthAt p) ∧ count (article p) (lengthAt p)=p ∧
  ∀ w n, ¬HasOverlap w n → count w n=p → lengthAt p ≤ n

theorem journal (p : Nat) (hp : 3≤p) : Claim p := by
  obtain ⟨f,_,c⟩ := construction (p-3)
  refine ⟨(free_iff _ _).mp f,c.trans (by omega),?_⟩
  intro w n g e
  exact shortest _ ((free_iff _ _).mpr g).near (by omega)

theorem full (p : Nat) (hp : 3≤p) :
    3*lengthAt p=34*4^(p-3)+2 ∧
    (∀ w n, Near w n → p≤count w n → lengthAt p ≤ n) ∧
    (∀ w, (Near w (lengthAt p) ∧ p≤count w (lengthAt p)) ↔
      Twin w (article p) (lengthAt p)) := by
  have e : p-3+3=p := by omega
  refine ⟨?_,?_,?_⟩
  · unfold lengthAt
    have s := size_eq (p-3)
    rw [Nat.pow_add] at s
    omega
  · intro w n g c
    exact shortest _ g (by omega)
  · intro w
    have q := unique_shortest (w:=w) (p-3)
    rw [e] at q
    exact q

theorem exact_class (p : Nat) (hp : 3≤p) (w : Word) :
    (¬HasOverlap w (lengthAt p) ∧ count w (lengthAt p)=p) ↔
      Twin w (article p) (lengthAt p) := by
  constructor
  · rintro ⟨g,c⟩
    exact ((full p hp).2.2 w).mp ⟨((free_iff _ _).mpr g).near, c.ge⟩
  · intro t
    have f := journal p hp
    exact ⟨(free_iff _ _).mp (t.free ((free_iff _ _).mpr f.1)), t.count_eq.trans f.2.1⟩

end Borders
