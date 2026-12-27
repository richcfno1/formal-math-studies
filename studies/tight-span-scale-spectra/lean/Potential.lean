import Pins

namespace SpanScale
noncomputable section
variable {X Y I : Type}

def Potential (w : MatrixOn I) := ∃ q : I → ℝ, ∀ i j, w i j ≤ q i - q j

def gain (D : MatrixOn X) (L U : MatrixOn Y) (x : Pin Y → X) : MatrixOn (Pin Y) :=
  fun i j => need D U x i (mate j) - offset D L x j

variable {D : MatrixOn X} {L U : MatrixOn Y} {x : Pin Y → X}

theorem dual (hd : Law D) (hu : Law U) :
    Feasible D L U x ↔ Potential (gain D L U x) := by
  constructor
  · rintro ⟨p,hc,hp⟩
    refine ⟨p,fun i j => ?_⟩
    unfold gain
    linarith [hp i (mate j),hc j]
  · rintro ⟨q,hq⟩
    let p (i : Pin Y) := (q i - q (mate i) + offset D L x i) / 2
    refine ⟨p,fun i => ?_,fun i j => ?_⟩
    · unfold p
      rw [flip_twice,offset_flip hd]
      linarith
    · have a := hq i (mate j)
      have b := hq j (mate i)
      have he : need D U x j i = need D U x i j := by
        unfold need
        rw [hd.symm,hu.symm]
      unfold gain at a b
      rw [flip_twice,offset_flip hd] at a b
      unfold p
      linarith

/-- Eliminate possible intermediate labels in a prescribed order. -/
def close (w : MatrixOn I) : List I → MatrixOn I
  | [] => w
  | k :: s => fun i j =>
    max (close w s i j) (close w s i k + close w s k j)

theorem dominates_edge (w : MatrixOn I) (s : List I) (i j : I) :
    w i j ≤ close w s i j := by
  induction s with
  | nil => exact le_rfl
  | cons k s ih => exact ih.trans (le_max_left _ _)

theorem route_upper {w : MatrixOn I} {q : I → ℝ} (hq : ∀ i j, w i j ≤ q i - q j)
    (s : List I) (i j : I) : close w s i j ≤ q i - q j := by
  induction s generalizing i j with
  | nil => exact hq _ _
  | cons k s ih =>
    exact max_le (ih i j) (by linarith [ih i k,ih k j])

theorem triangle {w : MatrixOn I} {s : List I} (hn : ∀ i, close w s i i ≤ 0)
    {k : I} (hk : k ∈ s) (i j : I) :
    close w s i k + close w s k j ≤ close w s i j := by
  induction s generalizing i j with
  | nil => simp at hk
  | cons a s ih =>
    have h0 (u : I) : close w s u u ≤ 0 := (le_max_left _ _).trans (hn u)
    rw [close]
    rw [← max_add_add_right, ← max_add_add_left, ← max_add_add_left]
    have h1 := le_max_left (close w s i j) (close w s i a + close w s a j)
    have h2 := le_max_right (close w s i j) (close w s i a + close w s a j)
    rcases List.mem_cons.mp hk with he|hm
    · subst k
      exact max_le (max_le h2 (by linarith [h0 a]))
        (max_le (by linarith [h0 a]) (by linarith [h0 a]))
    have t := ih h0 hm
    exact max_le (max_le ((t i j).trans h1) (by linarith [t i a]))
      (max_le (by linarith [t a j]) (by linarith [t a a,h0 a]))

theorem potential_test [Nonempty I] (w : MatrixOn I) {s : List I} (hs : ∀ i, i ∈ s) :
    Potential w ↔ ∀ i, close w s i i ≤ 0 := by
  constructor
  · rintro ⟨q,h⟩ i
    simpa using route_upper h s i i
  · intro h
    obtain ⟨z⟩ := ‹Nonempty I›
    exact ⟨fun i => close w s i z, fun i j => le_sub_iff_add_le.mpr
      ((add_le_add_left (dominates_edge w s i j) _).trans (triangle h (hs j) i z))⟩

end
end SpanScale
