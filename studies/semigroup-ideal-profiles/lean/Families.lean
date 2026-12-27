import Staircase
import Mathlib.Data.Nat.Find

namespace IdealWidth
open Finset
open scoped Classical

abbrev Family := Finset (Set ℕ)

def Run (A : Family) : ℕ → Set ℕ → Prop
  | 0,I => I ∈ A
  | n+1,I => I ∈ A ∧ ∃ J, Run A n J ∧ J ⊂ I

def Admissible (S : Set ℕ) (h : ℕ) (A : Family) :=
  (∀ I ∈ A, Normal S I) ∧ ∀ n I, Run A n I → n ≤ h

def Attains (S : Set ℕ) (h b : ℕ) := ∃ A, Admissible S h A ∧ A.card = b

def Tagged (A : Family) (h : ℕ) (t : Set ℕ → ℕ) :=
  (∀ I ∈ A, t I ≤ h) ∧ ∀ I ∈ A, ∀ J ∈ A, I ⊂ J → t I < t J

variable {d h : ℕ} {S I J : Set ℕ} {A : Family} {t : Set ℕ → ℕ}

theorem run_mem {n : ℕ} (h : Run A n I) : I ∈ A := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem tagging :
    (∀ n I, Run A n I → n ≤ h) ↔ ∃ t, Tagged A h t := by
  constructor
  · intro ha
    let t := fun I => Nat.findGreatest (fun n => Run A n I) h
    refine ⟨t,fun _ _ => Nat.findGreatest_le _,?_⟩
    intro I hi J hj he
    have hx : Run A (t I) I :=
      Nat.findGreatest_spec (P := fun n => Run A n I) (Nat.zero_le h) hi
    have hy : Run A (t I+1) J := ⟨hj,I,hx,he⟩
    exact Nat.le_findGreatest (P := fun n => Run A n J) (ha _ _ hy) hy
  · rintro ⟨t,ht⟩ n I hr
    suffices n ≤ t I from this.trans (ht.1 I (run_mem hr))
    induction n generalizing I with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨hi,J,hj,he⟩ := hr
      exact Nat.succ_le_of_lt ((ih J hj).trans_lt (ht.2 J (run_mem hj) I hi he))

theorem ordinary_width :
    Admissible S 0 A ↔ (∀ I ∈ A, Normal S I) ∧ ∀ I ∈ A, ∀ J ∈ A, I ⊆ J → I = J := by
  rw [Admissible,tagging]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,ht⟩ I hi J hj hij
    by_contra hn
    have := ht.2 I hi J hj ⟨hij,fun h => hn (Set.Subset.antisymm hij h)⟩
    have := ht.1 J hj
    omega
  · intro ha
    refine ⟨fun _ => 0,fun _ _ => le_rfl,?_⟩
    intro I hi J hj he
    exact (he.2 (ha I hi J hj he.1).ge).elim

noncomputable def point (d : ℕ) (t : Set ℕ → ℕ) (I : Set ℕ) :=
  liftVec (t I) (coords d I)

noncomputable def points (d : ℕ) (t : Set ℕ → ℕ) (A : Family) := A.image (point d t)

theorem point_order (hs : Numerical d S) (hi : Normal S I) (hj : Normal S J)
    (he : point d t I ≤ point d t J) : J ⊆ I :=
  (inclusion (closed hs hj) (closed hs hi)).mpr (fun i => he (some i))

theorem point_inj (hs : Numerical d S) (hi : Normal S I) (hj : Normal S J)
    (he : point d t I = point d t J) : I = J :=
  Set.Subset.antisymm (point_order hs hj hi he.ge) (point_order hs hi hj he.le)

theorem lift_family (hs : Numerical d S) (ha : ∀ I ∈ A, Normal S I) (ht : Tagged A h t) :
    (points d t A).card = A.card ∧ points d t A ⊆ cube (liftVec h (coords d S)) ∧
      Free (points d t A) := by
  refine ⟨card_image_iff.mpr (fun I hi J hj => point_inj hs (ha I hi) (ha J hj)),?_,?_⟩
  · intro x hx
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
    apply cube_iff.mpr
    intro j
    cases j with
    | none => exact ht.1 I hi
    | some i =>
      exact ((inclusion (closed hs (self_normal hs)) (closed hs (ha I hi))).mp
        (contains (ha I hi))) i
  · intro x hx y hy he
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hy
    have ho := point_order hs (ha I hi) (ha J hj) he
    by_cases hn : J = I
    · rw [hn]
    have hl := ht.2 J hj I hi ⟨ho,fun h => hn (Set.Subset.antisymm ho h)⟩
    exact (hl.not_ge (he none)).elim

theorem profile_bound (hs : Numerical d S) (ha : Admissible S h A) :
    A.card ≤ profile h (coords d S) := by
  obtain ⟨_,ht⟩ := tagging.mp ha.2
  obtain ⟨hc,hb,hf⟩ := lift_family hs ha.1 ht
  rw [← hc]
  exact sperner hb hf

end IdealWidth
