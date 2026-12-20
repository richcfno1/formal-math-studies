import Counting
import Shape

/-! An infinite family of counterexamples to Knor–Škrekovski–Tepeh, Conjecture 4.5. -/
namespace Wiener
open scoped Classical

theorem family (m : ℕ) (huge : 10^20 ≤ 2*m) :
    Simple (cone m) ∧ TwoConnected (cone m) ∧ Chordal (cone m) ∧
    ∃ E, Orientation (cone m) E ∧
      ∀ D, Orientation (cone m) D → Strong D → W D < W E := by
  have hm : 2 ≤ m := by omega
  have g : LocalBase (cone m) none :=
    ⟨simple_cone m,fun u hu => by cases u <;> first | contradiction | trivial,
      fun u hu => by convert four_cone m u hu using 1; congr 2,triangle_cone m hm⟩
  have size : Fintype.card (Vertex m) = 2*m+1 := by
    simp only [Vertex,Base,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨E,oE,lo⟩ := lower m hm
  refine ⟨simple_cone m,two_cone m hm,chordal_cone m,E,oE,?_⟩
  intro D o s
  have hi := strict_upper g o s size huge
  push_cast at hi
  omega

theorem refute : ¬ Conjecture := by
  intro claim
  obtain ⟨simple,two,chordal,E,oE,better⟩ := family (5*10^19) (by decide)
  obtain ⟨D,o,s,optimal⟩ := claim _ _ simple two chordal
  exact not_le_of_gt (better D o s) (optimal E oE)

end Wiener
