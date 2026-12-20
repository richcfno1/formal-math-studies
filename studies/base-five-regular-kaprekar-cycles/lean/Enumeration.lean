import Codes

noncomputable section
namespace Kaprekar
open Finset


abbrev Members (n s : ℕ) := {x : ℕ //
  x < 5^n ∧ (idx n x).d0=s ∧ Loop (T n) (fun y => (idx n y).regular) x}

variable {r s k n x : ℕ}

theorem lift_integer {i : Index} (e : i.size=n) (a : i.d0=s) (h : Member i x) :
    ∃ t : Members n s, t.val=x := by
  subst n
  exact ⟨⟨x,h.1,by rw [h.2.1,a],h.2.2⟩,rfl⟩

theorem from_members (t : Members n s) : Member (idx n t.val) t.val := by
  rw [Member,idx_size]
  exact ⟨t.property.1,rfl,t.property.2.2⟩

theorem recover_member (odd : r%2=1) (e : n=2^k*r+2*s) (t : Members n s) :
    ∃ u : Codes r, Member (packed s (2^k) u.val) t.val := by
  have z := from_members t
  obtain ⟨p,j,u,_,g,w⟩ := (classification _).mp z.reg
  have v := t.property.2.1
  rw [w] at v
  change p=s at v
  subst p
  have y := congrArg Index.size w
  rw [idx_size,packed_size,e] at y
  obtain ⟨rfl,m⟩ := odd_factor odd g.odd (Nat.add_right_cancel y)
  rw [w] at z
  exact ⟨⟨u,g,m.symm⟩,z⟩

theorem count_members (hs : 0<s) (odd : r%2=1) (k : ℕ) :
    Nat.card (Members (2^k*r+2*s) s) = (r-3)^2 / 12 := by
  rw [← codes_count odd]
  apply matching (R:=fun t u => Member (packed s (2^k) u.val) t.val)
  · intro t
    obtain ⟨u,p⟩ := recover_member (k:=k) odd rfl t
    refine ⟨u,p,?_⟩
    intro v q
    have a := p.2.1
    have b := q.2.1
    rw [packed_size,u.property.2] at a
    rw [packed_size,v.property.2] at b
    exact Subtype.ext (packed_inj s (by positivity : 0<2^k) (b.symm.trans a))
  intro u
  obtain ⟨x,t⟩ := (packed_cycle u.property.1 hs (by positivity : 0<2^k)).member
  obtain ⟨v,e⟩ := lift_integer (show (packed s (2^k) u.val).size=2^k*r+2*s by
    rw [packed_size,u.property.2]) (show (packed s (2^k) u.val).d0=s by rfl) t
  refine ⟨v,by dsimp; rw [e]; exact t,?_⟩
  intro w g
  exact Subtype.ext ((g.unique t).trans e.symm)

abbrev Primitives (n : ℕ) := {x : ℕ //
  x < 5^n ∧ Loop (T n) (fun y => (idx n y).primitive) x}

theorem count_primitive (odd : r%2=1) (k : ℕ) :
    Nat.card (Primitives (2^k*r+2)) = (r-3)^2 / 12 := by
  have t (n : ℕ) : Primitives n = Members n 1 := by
    unfold Primitives Members
    congr 1
    funext x
    apply propext
    constructor
    · rintro ⟨p,g⟩
      exact ⟨p,g.now.2,g.1,fun j => (g.2 j).1⟩
    rintro ⟨p,z,g⟩
    have w := (from_members (show Members n 1 from ⟨x,p,z,g⟩)).lift z
    simp only [PrimitiveMember,idx_size] at w
    exact ⟨p,w.2.2⟩
  rw [t]
  exact count_members (by decide : 0<1) odd k

end Kaprekar
