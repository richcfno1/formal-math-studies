import Twins
namespace Borders

variable {w v : Word} {m n : Nat}

theorem first_step (h : Near w n) (hn : 12<n) (e : Optimal w n) :
    ∃ v m, Cut w n v m 1 1 ∧ Near v m ∧ Tight v m ∧
      weight v (rhs v m)=2 ∧ offset v (rhs v m)=128 := by
  obtain ⟨t,y,x⟩ := tight_of_optimal h (by omega) e
  have l := t.longer h hn
  obtain ⟨v,m,a,b,f⟩ := decompose h (by omega) l
  have g := f.descend h
  have := f.size
  obtain ⟨r,s⟩ := (f.carry h (by omega) l (invariant _ _ g (by omega))).2 t
  obtain ⟨rfl,rfl,z,c⟩ := s.1 y x
  exact ⟨v,m,f,g,r,z,c⟩

theorem second_step (h : Near v (2*n)) (hn : 12≤n) (t : Tight v (2*n))
    (z : weight v (rhs v (2*n))=2) (c : offset v (rhs v (2*n))=128) :
    ∃ u, Cut v (2*n) u n 0 0 ∧ Near u n ∧ Optimal u n := by
  have l := t.longer h (by omega)
  obtain ⟨u,m,a,b,e⟩ := decompose h (by omega) l
  have g := e.descend h
  have := e.size
  obtain ⟨r,s⟩ := (e.carry h (by omega) l (invariant _ _ g (by omega))).2 t
  obtain ⟨rfl,rfl,y,x⟩ := s.2 z c (by omega)
  have eq : m=n := by omega
  subst m
  unfold Tight at r
  rw [y,x,Nat.mul_one] at r
  exact ⟨u,e,g,r⟩

theorem classify (t : Nat) (g : Near w (size t)) (o : Optimal w (size t)) :
    Twin w (A t) (size t) := by
  induction t generalizing w with
  | zero => exact seed_unique g o
  | succ t ih =>
    have hn := size_min t
    rw [size] at g o
    obtain ⟨v,m,f,h,tight,z,c⟩ := first_step g (by omega) o
    have := f.size
    have eq : m=2*size t := by omega
    subst m
    obtain ⟨u,e,k,r⟩ := second_step h hn tight z c
    have i : Cut (mu (A t)) (2*size t) (A t) (size t) 0 0 :=
      ⟨by decide,by decide,by omega,fun _ _ => rfl⟩
    have j : Cut (A (t+1)) (4*size t-2) (mu (A t)) (2*size t) 1 1 :=
      ⟨by decide,by decide,by omega,fun _ _ => rfl⟩
    exact ((ih k r).lift e i).lift f j

theorem unique_shortest (t : Nat) :
    (Near w (size t) ∧ t+3≤count w (size t)) ↔ Twin w (A t) (size t) := by
  constructor
  · rintro ⟨g,h⟩
    refine classify t g ?_
    unfold Optimal
    rw [exact_count g (by omega) h (size_eq t).symm, size_eq]
  · intro h
    obtain ⟨g,_,q⟩ := construction t
    exact ⟨(h.free g).near,(h.count_eq.trans q).ge⟩

end Borders
