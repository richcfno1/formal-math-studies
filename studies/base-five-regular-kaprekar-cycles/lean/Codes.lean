import Counting

noncomputable section
namespace Kaprekar
open Finset


abbrev Codes (r : ℕ) := {u : Triple // Good u ∧ mass u=r}

variable {r : ℕ}

def ascending (p : Pairs r) :=
  let x := p.val.1+1
  let y := x+p.val.2+1
  [x,y,r-x-y]

theorem ascending_valid (p : Pairs r) : Three r (ascending p) := by
  have t := p.property
  refine ⟨_,_,_,rfl,?_⟩
  omega

theorem ascending_unique (p q : Pairs r) (e : (ascending p).Perm (ascending q)) : p=q := by
  have t := p.property
  have g := q.property
  unfold ascending at e
  rw [perm3] at e
  apply Subtype.ext
  exact Prod.ext (by omega) (by omega)

theorem ascending_all {l : List ℕ} (h : Three r l) : ∃! p : Pairs r, (ascending p).Perm l := by
  suffices ∃ p : Pairs r, (ascending p).Perm l by
    obtain ⟨p,t⟩ := this
    exact ⟨p,t,fun q u => ascending_unique q p (u.trans t.symm)⟩
  obtain ⟨x,y,z,rfl,px,py,pz,t,f,k,e⟩ := h
  have aux (i j k : ℕ) (p : 0 < i) (q : i < j) (v : j < k) (t : i+j+k=r)
      (e : [i,j,k].Perm [x,y,z]) :
      ∃ p : Pairs r, (ascending p).Perm [x,y,z] := by
    refine ⟨⟨(i-1,j-i-1),by simp only;omega⟩,?_⟩
    simp only [ascending]
    rwa [show i-1+1=i by omega,show i+(j-i-1)+1=j by omega,show r-i-j=k by omega]
  rcases (show (x<y ∧ y<z) ∨ (x<z ∧ z<y) ∨ (y<x ∧ x<z) ∨
    (y<z ∧ z<x) ∨ (z<x ∧ x<y) ∨ (z<y ∧ y<x) by omega) with a|a|a|a|a|a
  · exact aux x y z px a.1 a.2 e (.refl _)
  · exact aux x z y px a.1 a.2 (by omega) (by rw [perm3]; simp)
  · exact aux y x z py a.1 a.2 (by omega) (by rw [perm3]; simp)
  · exact aux y z x py a.1 a.2 (by omega) (by rw [perm3]; simp)
  · exact aux z x y pz a.1 a.2 (by omega) (by rw [perm3]; simp)
  exact aux z y x pz a.1 a.2 (by omega) (by rw [perm3]; simp)

theorem codes_count (odd : r%2=1) : Nat.card (Codes r) = (r-3)^2 / 12 := by
  rw [← count_pairs odd]
  apply matching (R:=fun u p => (ascending p).Perm (parts u.val))
  · intro u
    apply ascending_all
    have t := u.property.1.three
    rw [u.property.2] at t
    exact t
  intro p
  obtain ⟨u,t,v,g⟩ := realized odd (ascending_valid p)
  refine ⟨⟨u,t,v⟩,g.symm,?_⟩
  intro q e
  exact Subtype.ext (parts_inj q.property.1 t (e.symm.trans g.symm))

theorem odd_factor {r m j k : ℕ} (a : r%2=1) (b : m%2=1)
    (e : 2^j*r=2^k*m) : j=k ∧ r=m := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp_all
    | succ k => rw [pow_zero,one_mul,pow_succ',mul_assoc] at e; omega
  | succ j ih =>
    cases k with
    | zero => rw [pow_zero,one_mul,pow_succ',mul_assoc] at e; omega
    | succ k =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at e
      have t := ih (Nat.mul_left_cancel (by decide : 0 < 2) e)
      omega

end Kaprekar
