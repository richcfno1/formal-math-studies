import Rows

noncomputable section
namespace WaveGain
open Finset

open scoped Classical
abbrev Tag := Option Bool

def sign : Tag → ℝ
  | none => 0
  | some true => 1
  | some false => -1

variable {S : Type} (F : Frame S) (u : S → Tag)

def signs (i : S) := sign (u i)
def field (x : S → ℝ) (i : S) := signs u i * x i

def plusRow (i : S) : Row S :=
  ⟨F.left i,F.right i,F.α i * signs u (F.left i),F.β i * signs u (F.right i),
    Plus (spatial F (signs u) i)⟩

def minusRow (i : S) : Row S :=
  ⟨F.left i,F.right i,-(F.α i * signs u (F.left i)),-(F.β i * signs u (F.right i)),
    Minus (spatial F (signs u) i)⟩

theorem plus_row (x : S → ℝ) (i : S) : obey x (plusRow F u i) ↔
    cmp (Plus (spatial F (signs u) i)) 0 (temporal F (field u x) i) := by
  simp only [obey,plusRow,temporal,field,mul_assoc]

theorem minus_row (x : S → ℝ) (i : S) : obey x (minusRow F u i) ↔
    cmp (Minus (spatial F (signs u) i)) (temporal F (field u x) i) 0 := by
  simp only [obey,minusRow,temporal,field,neg_mul,mul_assoc,← neg_add,cmp,
    Left.nonneg_neg_iff,Left.neg_pos_iff]

theorem mask_field (x : S → ℝ) (i j : S) :
    spatial F (field u x) i j = spatial F (signs u) i j * x j := by
  unfold spatial field
  split <;> simp

variable {x : S → ℝ}

theorem field_zero (hx : ∀ i, 0 < x i) (i : S) :
    field u x i = 0 ↔ u i = none := by
  unfold field signs
  rcases u i with _|b
  · simp [sign]
  · cases b <;> simp [sign,(hx i).ne']

theorem cone_field (hx : ∀ i, 0 < x i) (i : S) (y : ℝ) :
    Cone (spatial F (field u x) i) y ↔ Cone (spatial F (signs u) i) y := by
  have hp : Plus (spatial F (field u x) i) ↔ Plus (spatial F (signs u) i) := by
    unfold Plus
    exact exists_congr fun j => by rw [mask_field,mul_pos_iff_of_pos_right (hx j)]
  have hn : Minus (spatial F (field u x) i) ↔ Minus (spatial F (signs u) i) := by
    unfold Minus
    exact exists_congr fun j => by rw [mask_field]; simpa only [zero_mul] using
      (mul_lt_mul_iff_left₀ (b := spatial F (signs u) i j) (c := 0) (hx j))
  simp only [Cone,hp,hn]

variable [Fintype S]

def rows : Finset (Row S) :=
  ((univ.filter fun i => u i = none ∧ ¬ Minus (spatial F (signs u) i)).image (plusRow F u)) ∪
  ((univ.filter fun i => u i = none ∧ ¬ Plus (spatial F (signs u) i)).image (minusRow F u))

def Local := ∀ v ∈ rows F u, viable v
def edges := (rows F u).biUnion convertRow

theorem mask_rows (hx : ∀ i, 0 < x i) :
    Wave F (field u x) ↔ ∀ v ∈ rows F u, obey x v := by
  rw [compatible]
  simp_rw [field_zero u hx,cone_field F u hx]
  simp only [Cone,rows,mem_union,mem_image,mem_filter,
    mem_univ,true_and]
  constructor
  · intro h v hv
    rcases hv with ⟨i,⟨hi,he⟩,rfl⟩|⟨i,⟨hi,he⟩,rfl⟩
    · exact (plus_row _ _ _ i).mpr ((h i hi).1 he)
    · exact (minus_row _ _ _ i).mpr ((h i hi).2 he)
  · intro h i hi
    exact ⟨fun e => (plus_row _ _ _ i).mp (h _ (.inl ⟨i,⟨hi,e⟩,rfl⟩)),
      fun e => (minus_row _ _ _ i).mp (h _ (.inr ⟨i,⟨hi,e⟩,rfl⟩))⟩

theorem factorization (hx : ∀ i, 0 < x i) :
    Wave F (field u x) ↔ Local F u ∧ ∀ e ∈ edges F u, satisfies x e := by
  rw [mask_rows F u hx]
  simp_rw [row_iff hx]
  constructor
  · intro h
    refine ⟨fun v hv => (h v hv).1, ?_⟩
    intro e he
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
    exact (h v hv).2 e he
  · rintro ⟨h,g⟩ v hv
    exact ⟨h v hv,fun e he => g _ (mem_biUnion.mpr ⟨v,hv,he⟩)⟩

end WaveGain
