import Edges

/-! A distance inequality on a family of graphs lifts to all their line graphs. -/
namespace Ratio
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype I] {H : Graph V} {C : I → Graph V} {a : ℕ}

def Triangle (H : Graph V) : Prop := ∃ x y z, H.adj x y ∧ H.adj y z ∧ H.adj z x

theorem Triangle.line (t : Triangle H) : Triangle (Ratio.line H) := by
  obtain ⟨x,y,z,xy,yz,zx⟩ := t
  have ne (u v w : V) (uv : H.adj u v) (wu : H.adj w u) :
      ({u,v} : Finset V) ≠ {v,w} := by
    intro e
    have f : u ∈ ({v,w} : Finset V) := e ▸ (by simp : u ∈ ({u,v} : Finset V))
    simp [H.ne uv,(H.ne wu).symm] at f
  have ab : Edge H {x,y} := ⟨x,y,xy,rfl⟩
  have bc : Edge H {y,z} := ⟨y,z,yz,rfl⟩
  have ca : Edge H {z,x} := ⟨z,x,zx,rfl⟩
  exact ⟨{x,y},{y,z},{z,x},⟨ab,bc,ne x y z xy zx,y,by simp,by simp⟩,
    ⟨bc,ca,ne y z x yz xy,z,by simp,by simp⟩,⟨ca,ab,ne z x y zx yz,x,by simp,by simp⟩⟩

structure Bound (C : I → Graph V) (H : Graph V) (a : ℕ) : Prop where
  base : Connected H
  conn : ∀ i, Connected (C i)
  sub : ∀ i, Sub (C i) H
  count : Fintype.card I ≤ a
  pairs : ∀ x y, (∑ i, d (C i) x y) ≤ a*d H x y

theorem Bound.next {e f : Finset V} (b : Bound C H a)
    (left : Edge H e) (right : Edge H f) (ne : e ≠ f) :
    (∑ i, d (line (C i)) e f) + a ≤ a*d (line H) e f + Fintype.card I := by
  obtain ⟨x,hx,y,hy,eq⟩ := endpoint_min b.base left right ne
  have h := sum_le_sum (s:=univ) fun i _ => line_any (b.conn i) hx hy
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  rw [eq,Nat.mul_add,Nat.mul_one]
  have q := b.pairs x y
  omega

theorem Bound.lift (b : Bound C H a) : Bound (fun i => line (C i)) (line H) a := by
  refine ⟨b.base.line,fun i => (b.conn i).line,fun i => (b.sub i).line,b.count,?_⟩
  intro e f
  by_cases eq : e = f
  · subst f; simp [d_self]
  by_cases l : Edge H e
  · by_cases r : Edge H f
    · have t := b.next l r eq
      have c := b.count
      omega
    · have z (i : I) : d (line (C i)) e f = 0 := by
        rw [d_symm]
        exact d_absent (fun h => r ((b.sub i).edge h)) e
      simp [z]
  · have z (i : I) : d (line (C i)) e f = 0 :=
      d_absent (fun h => l ((b.sub i).edge h)) f
    simp [z]

variable [Fintype V]

theorem Bound.total (b : Bound C H a) :
    (∑ i, mass (C i)) ≤ a * mass H ∧
    ((∃ x y, (∑ i, d (C i) x y) < a*d H x y) → (∑ i, mass (C i)) < a * mass H) := by
  simp_rw [mass_all]
  rw [sum_comm (f:=fun i x => ∑ y, d (C i) x y), mul_sum]
  simp_rw [sum_comm (γ:=I) (α:=V),mul_sum]
  constructor
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ => b.pairs x y
  · rintro ⟨x,y,hxy⟩
    exact sum_lt_sum (fun u _ => sum_le_sum fun v _ => b.pairs u v)
      ⟨x,mem_univ _,sum_lt_sum (fun v _ => b.pairs x v) ⟨y,mem_univ _,hxy⟩⟩

theorem Bound.iterate (k : ℕ) (b : Bound C H a) (t : Triangle H) :
    (∑ i, iterMass (k+1) (C i)) ≤ a*iterMass (k+1) H ∧
    (Fintype.card I < a → (∑ i, iterMass (k+1) (C i)) < a*iterMass (k+1) H) := by
  induction k generalizing V with
  | zero =>
    refine ⟨b.lift.total.1,fun e => b.lift.total.2 ?_⟩
    obtain ⟨x,y,z,xy,_⟩ := t.line
    refine ⟨x,y,?_⟩
    have r := b.next xy.1 xy.2.1 xy.2.2.1
    omega
  | succ k ih =>
    exact ih b.lift t.line

end
end Ratio
