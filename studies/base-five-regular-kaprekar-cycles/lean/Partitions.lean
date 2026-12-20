import Permutation

noncomputable section
namespace Kaprekar
open Finset


def Three (r : ℕ) (l : List ℕ) : Prop :=
  ∃ x y z : ℕ, l = [x,y,z] ∧ 0<x ∧ 0<y ∧ 0<z ∧ x≠y ∧ y≠z ∧ z≠x ∧ x+y+z=r

variable {u v : Triple} {r x y z : ℕ}

theorem Good.three (h : Good u) : Three (mass u) (parts u) := by
  unfold Good at h
  refine ⟨_,_,_,rfl,?_⟩
  unfold mass
  omega

theorem abc {r x y z : ℕ} (h : r%2=1)
    (p : 0<x) (u : x<y) (v : y<z) (t : x+y+z=r) :
    ∃ a, Good a ∧ mass a=r ∧ (parts a).Perm [x,y,z] := by
  by_cases t₁ : x%2 = y%2
  · by_cases t₂ : x%2 = 0
    · refine ⟨⟨x,y-x,z⟩,?_⟩
      simp only [Good,mass,parts]
      rw [perm3]
      omega
    refine ⟨⟨y,z-y,x⟩,?_⟩
    simp only [Good,mass,parts]
    rw [perm3]
    omega
  by_cases t₂ : x%2 = 0
  · refine ⟨⟨x,z-x,y⟩,?_⟩
    simp only [Good,mass,parts]
    rw [perm3]
    omega
  refine ⟨⟨y,z-y,x⟩,?_⟩
  simp [Good,mass,parts,perm3]
  omega

theorem realized {l : List ℕ} (odd : r%2=1) (h : Three r l) :
    ∃ a, Good a ∧ mass a=r ∧ (parts a).Perm l := by
  obtain ⟨x,y,z,rfl,px,py,pz,t,f,k,e⟩ := h
  have aux (i j k : ℕ) (p : 0 < i) (q : i < j) (v : j < k) (t : i+j+k=r)
      (e : [i,j,k].Perm [x,y,z]) :
      ∃ a, Good a ∧ mass a=r ∧ (parts a).Perm [x,y,z] := by
    obtain ⟨a,ha,hb,w⟩ := abc odd p q v t
    exact ⟨a,ha,hb,w.trans e⟩
  rcases (show (x<y ∧ y<z) ∨ (x<z ∧ z<y) ∨ (y<x ∧ x<z) ∨
    (y<z ∧ z<x) ∨ (z<x ∧ x<y) ∨ (z<y ∧ y<x) by omega) with a|a|a|a|a|a
  · exact aux x y z px a.1 a.2 e (.refl _)
  · exact aux x z y px a.1 a.2 (by omega) (by rw [perm3];simp)
  · exact aux y x z py a.1 a.2 (by omega) (by rw [perm3];simp)
  · exact aux y z x py a.1 a.2 (by omega) (by rw [perm3];simp)
  · exact aux z x y pz a.1 a.2 (by omega) (by rw [perm3];simp)
  exact aux z y x pz a.1 a.2 (by omega) (by rw [perm3];simp)

theorem parts_inj (h : Good u) (g : Good v) (e : (parts u).Perm (parts v)) : u=v := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨x,y,z⟩ := v
  simp only [parts,perm3,Good,Triple.mk.injEq] at *
  omega

theorem Good.decode (h : Good u) (e : mass u=r) :
    (residues r u).map ZMod.val = parts u := by
  unfold Good at h
  unfold mass at e
  simp only [residues,parts,List.map_cons,List.map_nil,ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (by omega : u.a<r),Nat.mod_eq_of_lt (by omega : u.a+u.b<r),
    Nat.mod_eq_of_lt (by omega : u.c<r)]

theorem negval (a : ℕ) (l : 0<a) (k : a<r) :
    (-(a:ZMod r)).val = r-a := by
  have t : ((r-a:ℕ):ZMod r) = -(a:ZMod r) := by
    rw [Nat.cast_sub k.le,ZMod.natCast_self,zero_sub]
  rw [← t,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem Good.decode_neg (h : Good u) (e : mass u=r) :
    ((residues r u).map (-·)).map ZMod.val = [r-u.a,r-(u.a+u.b),r-u.c] := by
  unfold Good at h
  unfold mass at e
  simp only [residues,parts,List.map_cons,List.map_nil]
  rw [negval u.a (by omega) (by omega),negval (u.a+u.b) (by omega) (by omega),
    negval u.c (by omega) (by omega)]

theorem oriented (h : Good u) (g : Good v) (a : mass u=r) (b : mass v=r)
    (t : Same (residues r u) (residues r v)) : u=v := by
  rcases t with t|t
  · have p := t.map ZMod.val
    rw [h.decode a,g.decode b] at p
    exact parts_inj h g p
  have p := t.map ZMod.val
  rw [h.decode a,g.decode_neg b] at p
  have z := p.sum_eq
  simp only [parts,List.sum_cons,List.sum_nil] at z
  unfold Good at h g
  unfold mass at a b
  omega

end Kaprekar
