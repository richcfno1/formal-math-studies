import Clipped

namespace Guards
namespace Uneven

open SimpleGraph Spider

variable {m k : ℕ}

def back (m : ℕ) : Fin (m+3) := ⟨2,by omega⟩

def extreme (m : ℕ) (h : 0<k) : Post (W m k) 3 :=
  Fin.cons (stub m h (back m)) (fun i : Fin 2 => long m k i (Fin.last k))

theorem apart (m : ℕ) (h : 0<k) : Separated (net m k) k (extreme m h) := by
  intro i j ne
  rw [distance]
  refine lt_of_lt_of_le ?_ (lower _ _)
  cases i using Fin.cases <;> cases j using Fin.cases
  · contradiction
  · rename_i j
    have e : back m ≠ leg m j := fun t => by
      have := congrArg Fin.val t
      simp [back,leg] at this
      omega
    simp [D,extreme,stub,long,pt,e]
    omega
  · rename_i i
    have e : leg m i ≠ back m := fun t => by
      have := congrArg Fin.val t
      simp [back,leg] at this
      omega
    simp [D,extreme,stub,long,pt,e]
    omega
  · rename_i i j
    have e : leg m i ≠ leg m j := fun t => ne (congrArg Fin.succ (Fin.ext (congrArg (Fin.val (n:=m+3)) t)))
    simp [D,extreme,long,pt,e]
    omega

def ready (m k : ℕ) : Post (W m k) 3 :=
  Fin.cons (hub m k) (fun i : Fin 2 => long m k i 0)

theorem cover (m k : ℕ) : Covers (net m k) k (ready m k) := by
  rintro ⟨x,t⟩
  rcases t with b|⟨⟨i,j⟩,rfl,e⟩
  · refine ⟨0,?_⟩
    rw [distance]
    exact (radius x).trans_le b
  · let z : Fin 2 := ⟨i.val,e⟩
    refine ⟨z.succ,?_⟩
    rw [distance,show ready m k z.succ=long m k z 0 by simp [ready]]
    exact first_step (m+3) k i j

theorem second (m : ℕ) (h : 2 ≤ k) (i : Fin 3) (y : W m k) :
    (net m k).dist (ready m k i) y ≤ 2*k := by
  rw [distance]
  have t := triangle (Spider.connected _ _) (ready m k i).val none y.val
  rw [dist_comm (v:=none),radius,radius] at t
  have d : depth (ready m k i).val ≤ 1 := by
    cases i using Fin.cases <;> simp [ready,hub,long,pt,depth]
  exact t.trans (by have := size y.val; omega)

theorem bounded (m : ℕ) (h : 2 ≤ k) (x y : W m k) :
    (net m k).dist x y ≤ 3*k := by
  rw [distance]
  exact (diameter _ _).trans (by omega)

theorem unbounded (m : ℕ) (h : 2 ≤ k) :
    gamma (net m k) k=3 ∧ offline (net m k) k=3 ∧ m+3 ≤ gamma (net m k) (k/2) := by
  have e : 0<k := by omega
  have a := packing_bound (joined _ _) (apart m e)
  have b := gamma_le_offline (net m k) k
  have c := offline_le (three (joined _ _) (bounded m h) (ready m k) (cover m k) (second m h))
  exact ⟨by omega,by omega,many m e⟩

end Uneven
end Guards
