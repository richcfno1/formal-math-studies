import Lowering

namespace SpanScale
open Finset
variable {X Y I : Type} {D : MatrixOn X} {U : MatrixOn Y}

/-- Interpolate upper bounds on selected values of an entire family of functions. -/
theorem interpolate [Fintype X] [Fintype I] [Nonempty I] (hd : Law D) (hu : Law U)
    (v : I → Y) (x : I → X) (p : I → ℝ)
    (h : ∀ i j, D (x i) (x j) ≤ p i + p j + U (v i) (v j)) :
    ∃ G : Y → X → ℝ, (∀ a, Tight D (G a)) ∧ Bounded U G ∧
      ∀ i, G (v i) (x i) ≤ p i := by
  classical
  let w (a : Y) (z : X) (i : I) := p i + U a (v i) + D z (x i)
  choose k _ hk using fun a z => exists_min_image univ (w a z) univ_nonempty
  let F (a : Y) (z : X) := w a z (k a z)
  have hmin (a : Y) (z : X) (i : I) : F a z ≤ w a z i := hk a z i (mem_univ _)
  have hf (a : Y) : Dominates D (F a) := by
    intro s t
    let i := k a s
    let j := k a t
    change D s t ≤ p i + U a (v i) + D s (x i) + (p j + U a (v j) + D t (x j))
    linarith [hd.tri s (x i) t,hd.tri (x i) (x j) t,hd.symm (x j) t,
      hu.tri (v i) a (v j),hu.symm a (v i),h i j]
  have hb : Bounded U F := by
    intro a b z
    refine (hmin a z (k b z)).trans ?_
    unfold F w
    linarith [hu.tri a b (v (k b z))]
  obtain ⟨G,hg,ht,hs⟩ := tighten hd hu hf hb
  refine ⟨G,ht,hs,fun i => (hg _ _).trans ((hmin _ _ i).trans ?_)⟩
  simp [w,hu.diag,hd.diag]

/-- One chosen host label per pattern vertex is sufficient in the trimming case. -/
theorem trim_sufficient [Fintype X] [Fintype Y] [Nonempty Y] (hd : Law D) (hu : Law U)
    (x : Y → X) (p : Y → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i j, i ≠ j → D (x i) (x j) = p i + p j + U i j) : Fits D U U := by
  have hn (i j : Y) : D (x i) (x j) ≤ p i + p j + U i j := by
    by_cases h' : i = j
    · subst j
      rw [hd.diag,hu.diag,add_zero]
      exact add_nonneg (hp _) (hp _)
    exact (h i j h').le
  obtain ⟨G,ht,hb,hg⟩ := interpolate hd hu id x p hn
  refine ⟨G,ht,hb,fun a b => ?_⟩
  by_cases he : a = b
  · subst b
    exact ⟨x a, by rw [hu.diag,add_zero]⟩
  apply (directed (ht b)).mpr
  exact ⟨x a,x b,(add_le_add_left (add_le_add (hg a) (hg b)) _).trans (h _ _ he).ge⟩

end SpanScale
