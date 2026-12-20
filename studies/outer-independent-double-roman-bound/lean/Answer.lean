import Triangles

namespace Roman.Family

open SimpleGraph
open scoped Classical

variable {k : ℕ}

theorem cactus (k : ℕ) : Cactus (graph k) := by
  intro C c D d e a b
  obtain ⟨i,rfl⟩ := form c
  obtain ⟨j,rfl⟩ := form d
  have t : i=j := by
    simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at a b
    rcases a with rfl|rfl|rfl <;> simp [core] at b <;> grind
  rw [t]

theorem atMost (k : ℕ) : (cycles (graph k)).card ≤ k+1 := by
  have b : cycles (graph k) ⊆ Finset.univ.image triangle := by
    intro C a
    obtain ⟨i,rfl⟩ := form a
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact (Finset.card_le_card b).trans (Finset.card_image_le.trans (by simp [Id]))

variable {f : V k → ℕ} (p : OIDR (graph k) f)
include p

theorem cost (i : Id k) (a : Fin 3) :
    2 ≤ f (tip i a)+f (core i a) ∧
    (f (core i a) ≠ 0 → 3 ≤ f (tip i a)+f (core i a)) := by
  by_cases z : f (tip i a)=0
  · rcases p.2.1 _ z with ⟨u,b,t⟩|⟨u,v,d,b,c,_,_⟩
    · rw [leaf b] at t
      omega
    exact (d ((leaf b).trans (leaf c).symm)).elim
  by_cases z' : f (tip i a)=1
  · obtain ⟨u,b,t⟩ := p.2.2.1 _ z'
    rw [leaf b] at t
    omega
  omega

theorem block (i : Id k) : 8 ≤ ∑ a : Fin 3, ∑ t : Bool, f (i,a,t) := by
  have d := p.2.2.2 _ _ (side i (show (0 : Fin 3) ≠ 1 by decide))
  have e := p.2.2.2 _ _ (side i (show (0 : Fin 3) ≠ 2 by decide))
  have h := p.2.2.2 _ _ (side i (show (1 : Fin 3) ≠ 2 by decide))
  have := cost p i 0
  have := cost p i 1
  have := cost p i 2
  simp only [Fin.sum_univ_succ,Fintype.sum_bool,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 8 ≤ f (tip i 0)+f (core i 0)+
    (f (tip i 1)+f (core i 1)+(f (tip i 2)+f (core i 2)))
  omega

omit p in
theorem lower (k : ℕ) : 8*(k+1) ≤ gamma (graph k) := by
  obtain ⟨g,h,t⟩ := attained (graph k)
  rw [← t,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => block h i)
  simpa [Id,mul_comm] using a

omit p in
theorem sharp (k : ℕ) :
    (graph k).Connected ∧ Cactus (graph k) ∧ Fintype.card (V k)=6*(k+1) ∧
    (cycles (graph k)).card=k+1 ∧ excess (graph k)=k+1 ∧ gamma (graph k)=8*(k+1) := by
  have m := order k
  have u := allConnected (connected k) (by omega)
  have v := excess_le (connected k)
  have d := atMost k
  have l := lower k
  exact ⟨connected k,cactus k,m,by omega,by omega,by omega⟩

end Roman.Family
