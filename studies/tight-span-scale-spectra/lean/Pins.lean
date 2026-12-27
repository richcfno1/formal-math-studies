import Cones

namespace SpanScale
noncomputable section
variable {X Y : Type}

/-- Two ends for each ordered demand. -/
abbrev Pin (Y : Type) := (Y × Y) × Bool

def src (i : Pin Y) := if i.2 then i.1.2 else i.1.1
def mate (i : Pin Y) : Pin Y := (i.1,!i.2)

theorem flip_twice (i : Pin Y) : mate (mate i) = i := by simp [mate]

def offset (D : MatrixOn X) (L : MatrixOn Y) (x : Pin Y → X) (i : Pin Y) :=
  D (x i) (x (mate i)) - L i.1.1 i.1.2

def need (D : MatrixOn X) (U : MatrixOn Y) (x : Pin Y → X) (i j : Pin Y) :=
  D (x i) (x j) - U (src i) (src j)

def Feasible (D : MatrixOn X) (L U : MatrixOn Y) (x : Pin Y → X) :=
  ∃ p : Pin Y → ℝ, (∀ i, p i + p (mate i) ≤ offset D L x i) ∧
    ∀ i j, need D U x i j ≤ p i + p j

variable {D : MatrixOn X} {L U : MatrixOn Y}

theorem offset_flip (hd : Law D) (L : MatrixOn Y) (x : Pin Y → X) (i : Pin Y) :
    offset D L x (mate i) = offset D L x i := by
  unfold offset
  rw [flip_twice,hd.symm]
  rfl

theorem pin_necessity (hd : Law D) (h : Fits D L U) :
    ∃ x, Feasible D L U x := by
  obtain ⟨F,ht,hb,hl⟩ := h
  choose u v he using fun a b => (directed (ht b)).mp (hl a b)
  let x (i : Pin Y) := if i.2 then v i.1.1 i.1.2 else u i.1.1 i.1.2
  refine ⟨x,fun i => F (src i) (x i),?_,?_⟩
  · rintro ⟨⟨a,b⟩,t⟩
    cases t <;> simp only [src,x,mate,offset,Bool.not_false,Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] <;> linarith [he a b,hd.symm (u a b) (v a b)]
  · intro i j
    unfold need
    linarith [(ht (src i)).1 (x i) (x j),hb (src i) (src j) (x j)]

theorem pin_test [Fintype X] [Fintype Y] [Nonempty Y] (hd : Law D) (hu : Law U) :
    Fits D L U ↔ ∃ x, Feasible D L U x := by
  refine ⟨pin_necessity hd,?_⟩
  rintro ⟨x,p,hc,hn⟩
  obtain ⟨F,ht,hb,hg⟩ := interpolate hd hu src x p fun i j =>
    sub_le_iff_le_add.mp (hn i j)
  refine ⟨F,ht,hb,fun a b => (directed (ht b)).mpr ?_⟩
  let i : Pin Y := ((a,b),false)
  refine ⟨x i,x (mate i),?_⟩
  exact (add_le_add_left (add_le_add (hg i) (hg (mate i))) _).trans
    (le_sub_iff_add_le.mp (hc i))

end
end SpanScale
