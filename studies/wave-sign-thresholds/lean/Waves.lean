import Mix

noncomputable section
namespace WaveGain
open Finset

open scoped Classical

/-- A spacetime stencil. A zero temporal coefficient encodes a missing term. -/
structure Frame (S : Type) where
  left : S → S
  right : S → S
  α : S → ℝ
  β : S → ℝ
  adjacent : S → S → Prop
  symmetric : ∀ i j, adjacent i j → adjacent j i

/-- The usual cylinder has cyclic time and undirected spatial slices. -/
def cylinder {V T : Type} (next : Equiv.Perm T) (a b : T × V → ℝ)
    (G : T → V → V → Prop) (sym : ∀ t i j, G t i j → G t j i) : Frame (T × V) where
  left i := (next.symm i.1,i.2)
  right i := (next i.1,i.2)
  α := a
  β := b
  adjacent i j := i.1 = j.1 ∧ G i.1 i.2 j.2
  symmetric _ _ h := ⟨h.1.symm, h.1 ▸ sym _ _ _ h.2⟩

structure Medium (S : Type) where
  weight : S → S → ℝ
  potential : S → ℝ
  pos : ∀ i j, 0 < weight i j
  sym : ∀ i j, weight i j = weight j i

variable {S : Type} (F : Frame S)

def temporal (x : S → ℝ) (i : S) := F.α i*x (F.left i)+F.β i*x (F.right i)

def spatial (x : S → ℝ) (i j : S) : ℝ :=
  if F.adjacent i j then x j else 0

variable [Fintype S]

def Solves (M : Medium S) (x : S → ℝ) :=
  ∀ i, temporal F x i = M.potential i*x i + ∑ j, M.weight i j * spatial F x i j

def Wave (x : S → ℝ) := ∃ M : Medium S, Solves F M x

theorem subtract {M : Medium S} {x y : S → ℝ} (hx : Solves F M x) (hy : Solves F M y) :
    Solves F M (x-y) := by
  intro i
  have h (j : S) : spatial F (x-y) i j = spatial F x i j - spatial F y i j := by
    unfold spatial
    split <;> simp
  simp only [h, Pi.sub_apply, mul_sub, sum_sub_distrib, temporal]
  have e := hx i
  have d := hy i
  unfold temporal at e d
  linarith

/-- Only one endpoint of a crossing edge constrains its weight. -/
theorem compatible (x : S → ℝ) :
    Wave F x ↔ ∀ i, x i = 0 → Cone (spatial F x i) (temporal F x i) := by
  constructor
  · rintro ⟨M,h⟩ i hi
    rw [h, hi, mul_zero, zero_add]
    exact cone_necessary (M.pos i)
  intro h
  have row (i : S) : ∃ w : S → ℝ, (∀ j, 0 < w j) ∧
      (x i = 0 → ∑ j, w j*spatial F x i j = temporal F x i) := by
    by_cases hi : x i = 0
    · obtain ⟨w,pw,hw⟩ := cone_sufficient (h i hi)
      exact ⟨w,pw,fun _ => hw⟩
    · exact ⟨fun _ => 1,fun _ => zero_lt_one,fun e => (hi e).elim⟩
  choose w pw hw using row
  let a (i j : S) := if x i = 0 then (if x j = 0 then 1 else w i j)
    else if x j = 0 then w j i else 1
  have ap (i j : S) : 0 < a i j := by
    unfold a
    split_ifs <;> first | exact zero_lt_one | apply pw
  have asy (i j : S) : a i j = a j i := by unfold a; split_ifs <;> rfl
  let b (i : S) := temporal F x i - ∑ j, a i j*spatial F x i j
  refine ⟨⟨a,fun i => b i/x i,ap,asy⟩,?_⟩
  intro i
  change temporal F x i = b i/x i*x i + ∑ j, a i j*spatial F x i j
  by_cases hi : x i = 0
  · rw [hi,mul_zero,zero_add,← hw i hi]
    apply sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [spatial, hj]
    · simp [a,hi,hj]
  · rw [div_mul_cancel₀ _ hi]
    exact (sub_add_cancel _ _).symm

end WaveGain
