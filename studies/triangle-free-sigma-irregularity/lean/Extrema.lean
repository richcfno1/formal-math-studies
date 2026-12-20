import Models

/-! Sharp maxima and equality classes for the two families. -/
namespace Irregularity
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]
variable {G : Graph V} {a k : ℤ}

def Maximizes (G : Graph V) (k : ℤ) : Prop :=
  Family G k ∧ ∀ H : Graph V, Family H k → twiceSigma H ≤ twiceSigma G

theorem exclusion (s : Scope (n V) k) (g : Family G k) (best : Best (n V) k a)
    (b : ¬ ∃ t, Model G k t) : loss (n V) k a < (n V)^4 - 8*twiceSigma G := by
  have hn : 2 ≤ n V := by unfold Scope at s; omega
  by_cases f : Full G
  · obtain ⟨A,B,p⟩ := f.sides g.2.1
    have ne : count (holes G A B) ≠ k :=
      fun h => b ⟨_,A,B,p,rfl,h⟩
    have nz : 0 < count (holes G A B) := by
      by_contra! bad
      have z : count (holes G A B) = 0 := by unfold count at *; omega
      have k1 : k=1 := by unfold Scope at s; omega
      exact g.2.2 k1 ⟨A,B,p,blank.mp z⟩
    have n4 : 4 ≤ n V := by
      have l := (p.room g.1 hn).2 nz
      have r := (p.flip.room g.1 hn).2 (by rwa [← p.mirror])
      linarith [p.total]
    have u := best.strict s n4
    rw [gap]
    by_cases one : count (holes G A B) = 1
    · have k0 : k=0 := by unfold Scope at s; omega
      rw [p.one one]
      nlinarith only [u.2.2 k0,sq_nonneg (n V^2-4*S G)]
    · have q := p.two_or_more g.1 hn (by omega)
      nlinarith only [u.2.1, mul_nonneg (show 0 ≤ n V by omega) (sub_nonneg.mpr q),
        sq_nonneg (n V^2-4*S G)]
  · have n4 : 4 ≤ n V := by by_contra! hu; exact f (tiny g.1 g.2.1 hn (by omega))
    exact (best.strict s n4).1.trans_le (nonfull_bound g.2.1 f)

theorem sharp (s : Scope (n V) k) (g : Family G k) (best : Best (n V) k a) :
    loss (n V) k a ≤ (n V)^4 - 8*twiceSigma G := by
  by_cases b : ∃ t, Model G k t
  · obtain ⟨t,mt⟩ := b
    rw [mt.value s]
    exact best.2 _ (mt.admissible s g.1)
  · exact (exclusion s g best b).le

theorem optimal (s : Scope (n V) k) (g : Family G k)
    (mt : Model G k a) (best : Best (n V) k a) : Maximizes G k := by
  refine ⟨g,fun H h => ?_⟩
  linarith [sharp s h best,mt.value s]

theorem attained (s : Scope (n V) k) :
    ∃ G : Graph V, Maximizes G k := by
  obtain ⟨_,best⟩ := exists_best s
  obtain ⟨H,f,m⟩ := realize s best.1
  exact ⟨H,optimal s f m best⟩

theorem exact_result (s : Scope (n V) k) (g : Family G k) :
    Maximizes G k ↔ ∃ a, Model G k a ∧ Best (n V) k a := by
  constructor
  · intro mx
    obtain ⟨a,best⟩ := exists_best s
    obtain ⟨H,h,m⟩ := realize s best.1
    have up := mx.2 H h
    have lo := m.value s
    have ex : ∃ t, Model G k t := by
      by_contra bad
      linarith [exclusion s g best bad]
    obtain ⟨t,mt⟩ := ex
    refine ⟨t,mt,mt.admissible s g.1,fun i hi => ?_⟩
    linarith [mt.value s,best.2 i hi]
  · rintro ⟨_,mt,best⟩
    exact optimal s g mt best

/-- Conjecture 6.1. Complete bipartite maximizers exist and every graph outside
that class has strictly smaller total irregularity. -/
theorem conjecture (hn : 2 ≤ n V) :
    ∃ H : Graph V, Connected H ∧ Free H ∧ CompleteBipartite H ∧
      ∀ G : Graph V, Connected G → Free G →
        twiceSigma G ≤ twiceSigma H ∧ (twiceSigma G = twiceSigma H → CompleteBipartite G) := by
  have s : Scope (n V) 0 := Or.inl ⟨rfl,hn⟩
  have cb {G : Graph V} (m : Maximizes G 0) : CompleteBipartite G := by
    obtain ⟨_,⟨A,B,p,_,z⟩,_⟩ := (exact_result s m.1).mp m
    exact ⟨A,B,p,blank.mp z⟩
  obtain ⟨H,mx⟩ := attained s
  refine ⟨H,mx.1.1,mx.1.2.1,cb mx,?_⟩
  intro G h f
  have g : Family G 0 := ⟨h,f,by simp⟩
  exact ⟨mx.2 G g,fun eq => cb ⟨g,fun T t => (mx.2 T t).trans eq.ge⟩⟩

/-- After excluding every complete bipartite graph, classify the remaining
maximizers by their single missing edge and the exact integer optimization. -/
theorem runner_up (hn : 10 ≤ n V) (h : Connected G) (f : Free G)
    (c : ¬ CompleteBipartite G) :
    (∀ H : Graph V, Connected H → Free H → ¬ CompleteBipartite H →
      twiceSigma H ≤ twiceSigma G) ↔
    ∃ A B, Sides G A B ∧ Best (n V) 1 (count A) ∧
      ∃ x ∈ A, ∃ y ∈ B, holes G A B = {(x,y)} := by
  have g : Family G 1 := ⟨h,f,fun _ => c⟩
  have s : Scope (n V) 1 := Or.inr ⟨rfl,hn⟩
  constructor
  · intro m
    have mx : Maximizes G 1 := ⟨g,fun H b => m H b.1 b.2.1 (b.2.2 rfl)⟩
    obtain ⟨_,⟨A,B,p,rfl,z⟩,best⟩ := (exact_result s g).mp mx
    obtain ⟨e,he⟩ := card_eq_one.mp (show #(holes G A B) = 1 by unfold count at z; omega)
    have m := (mem_hole.mp (show e ∈ holes G A B by simp [he])).1
    exact ⟨A,B,p,best,e.1,m.1,e.2,m.2,he⟩
  · rintro ⟨A,B,p,best,x,_,y,_,e⟩ H hc hf ncb
    have model : Model G 1 (count A) := ⟨A,B,p,rfl,by simp [e,count]⟩
    exact (optimal s g model best).2 _ ⟨hc,hf,fun _ => ncb⟩

end
end Irregularity
