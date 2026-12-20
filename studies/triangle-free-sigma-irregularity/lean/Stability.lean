import Sides

/-! Stability, including a bound at each individual missing pair. -/
namespace Irregularity
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]
variable {G : Graph V} {A B : Finset V} {e : V × V}

theorem Sides.incidence (p : Sides G A B) (he : e ∈ holes G A B) :
    n V - (d G e.1+d G e.2) =
      ∑ t ∈ holes G A B, ((if t.1=e.1 then 1 else 0)+(if t.2=e.2 then 1 else 0)) := by
  obtain ⟨⟨a,b⟩,_⟩ := mem_hole.mp he
  rw [p.weight (fun x => if x=e.1 then 1 else 0)
    (fun y => if y=e.2 then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',a,b,↓reduceIte,← p.total]
  ring

theorem Sides.local_limit (p : Sides G A B) (he : e ∈ holes G A B) :
    n V - count (holes G A B) - 1 ≤ d G e.1+d G e.2 := by
  have u : n V - (d G e.1+d G e.2) ≤
      ∑ t ∈ holes G A B, ((1:ℤ)+(if t=e then 1 else 0)) := by
    rw [p.incidence he]
    apply sum_le_sum
    intro t _
    by_cases x : t.1=e.1
    · by_cases y : t.2=e.2
      · have eq : t=e := Prod.ext x y
        simp [eq]
      · simp [x,y]; split <;> decide
    · simp [x]; split <;> split <;> decide
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq',he,↓reduceIte] at u
  unfold count; omega

theorem Sides.stability (p : Sides G A B) :
    2*count (holes G A B)*(n V - 1 - count (holes G A B)) ≤ deficit G := by
  have u := sum_le_sum (fun e he => p.local_limit (e:=e) he)
  rw [sum_const,nsmul_eq_mul] at u
  rw [p.payment]; unfold count at *
  linarith

theorem Sides.coarse (p : Sides G A B) (h : Connected G) (hn : 2 ≤ n V) :
    4*count (holes G A B) ≤ deficit G := by
  have u (e : V × V) (_ : e ∈ holes G A B) : 2 ≤ d G e.1 + d G e.2 := by
    obtain ⟨_,a⟩ := h.neighbor hn e.1
    obtain ⟨_,b⟩ := h.neighbor hn e.2
    have := pos a
    have := pos b
    omega
  have t := sum_le_sum u
  rw [sum_const,nsmul_eq_mul] at t
  rw [p.payment]; unfold count
  linarith

theorem Sides.two_or_more (p : Sides G A B) (h : Connected G) (hn : 2 ≤ n V)
    (k : 2 ≤ count (holes G A B)) : 4*(n V-3) ≤ deficit G := by
  by_cases q : count (holes G A B) ≤ n V - 3
  · nlinarith only [p.stability, mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr q)]
  · linarith [p.coarse h hn]

theorem Sides.zero (p : Sides G A B) (z : count (holes G A B) = 0) :
    deficit G = 0 := by
  have no : holes G A B = ∅ := card_eq_zero.mp (by unfold count at z; omega)
  rw [p.payment,no]; simp

theorem Sides.one (p : Sides G A B) (k : count (holes G A B) = 1) :
    deficit G = 2*(n V-2) := by
  obtain ⟨e,ep⟩ := card_eq_one.mp (show #(holes G A B) = 1 by unfold count at k; omega)
  have he : e ∈ holes G A B := by simp [ep]
  have inc := p.incidence he
  simp [ep] at inc
  rw [p.payment,ep,sum_singleton]; linarith

theorem CompleteBipartite.zero (b : CompleteBipartite G) : deficit G = 0 := by
  obtain ⟨A,B,p,c⟩ := b
  exact p.zero (blank.mpr c)

theorem Sides.room (p : Sides G A B) (h : Connected G) (hn : 2 ≤ n V) :
    1 ≤ count A ∧ (0 < count (holes G A B) → 2 ≤ count A) := by
  have ne : (univ : Finset V).Nonempty := by
    rw [← card_pos,card_univ]; unfold n at hn; omega
  obtain ⟨x,_⟩ := ne
  obtain ⟨y,xy⟩ := h.neighbor hn x
  have nz : A.Nonempty := by
    rcases p.mem x with a|b
    · exact ⟨x,a⟩
    · exact ⟨y,(p.mem y).resolve_right (fun c => p.right b c xy)⟩
  constructor
  · have := card_pos.mpr nz; unfold count; omega
  intro ht
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < #(holes G A B) by unfold count at ht; omega)
  obtain ⟨⟨a,b⟩,miss⟩ := mem_hole.mp he
  obtain ⟨z,ez⟩ := h.neighbor hn e.2
  have az := (p.mem z).resolve_right fun c => p.right b c ez
  have ne : z ≠ e.1 := by rintro rfl; exact miss (G.symm ez)
  have t := one_lt_card_iff.mpr (show ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b from ⟨z,e.1,az,a,ne⟩)
  unfold count; omega

theorem Sides.mirror (p : Sides G A B) :
    count (holes G A B) = count (holes G B A) := by
  linarith only [p.total_mass, p.flip.total_mass]

end
end Irregularity
