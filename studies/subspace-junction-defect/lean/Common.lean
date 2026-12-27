import Lifting


noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}


/-- Pack the largest possible diagonal given six separate ceilings.
The raw ceilings need not be the incidence data of one shape. -/
def pack (k o b c u v : ℤ) : Shape := ⟨k, o, b, c, min (u-b) (v-c)⟩

theorem pack_size (k o b c u v : ℤ) :
    size (pack k o b c u v) = k + o + min (u+c) (v+b) := by
  simp only [pack, size]
  omega

theorem pack_good {k o b c u v : ℤ} (hk : 0 ≤ k) (ho : 0 ≤ o)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : b ≤ u) (hv : c ≤ v) :
    Good (pack k o b c u v) := by
  simp only [Good, pack]
  omega

theorem pack_below {k o b c u v : ℤ} (hk : k ≤ p.k) (ho : o ≤ p.o)
    (hb : b ≤ p.b) (hc : c ≤ p.c) (hu : u ≤ p.b+p.d) (hv : v ≤ p.c+p.d) :
    Below (pack k o b c u v) p := by
  simp only [Below, pack]
  omega

def pivot (p q : Shape) : Shape :=
  pack (min p.k q.k) (min p.o q.o) (min p.b q.b) (min p.c q.c)
    (min (p.b+p.d) (q.b+q.d)) (min (p.c+p.d) (q.c+q.d))

def overlap (p q : Shape) : ℤ := size (pivot p q)

theorem pivot_good (hp : Good p) (hq : Good q) : Good (pivot p q) := by
  unfold Good at hp hq
  apply pack_good <;> omega

theorem pivot_below (p q : Shape) : Below (pivot p q) p ∧ Below (pivot p q) q :=
  ⟨pack_below (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
    (min_le_left _ _) (min_le_left _ _) (min_le_left _ _),
   pack_below (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)
    (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)⟩

theorem overlap_formula (p q : Shape) :
    overlap p q = min p.k q.k + min p.o q.o +
      min (min (p.b+p.d) (q.b+q.d) + min p.c q.c)
          (min (p.c+p.d) (q.c+q.d) + min p.b q.b) := pack_size ..

theorem overlap_upper (hp : Below r p) (hq : Below r q) : size r ≤ overlap p q := by
  rw [overlap_formula]
  unfold Below at hp hq
  unfold size
  omega

theorem overlap_comm (p q : Shape) : overlap p q = overlap q p := by
  simp only [overlap, pivot, min_comm q.k, min_comm q.o, min_comm q.b, min_comm q.c,
    min_comm (q.b + q.d), min_comm (q.c + q.d)]

theorem meet_bound (B C A T : Submodule K V) :
    rk (A ⊓ T) ≤ overlap (profile B C A) (profile B C T) := by
  rw [← profile_size B C]
  exact overlap_upper (profile_mono B C inf_le_left) (profile_mono B C inf_le_right)

/-- The source is fixed, including its position in the ambient space. -/
theorem optimal_meet (A : Submodule K V) (hq : Fits B C q) :
    ∃ T, profile B C T = q ∧ profile B C (A ⊓ T) = pivot (profile B C A) q ∧
      rk (A ⊓ T) = overlap (profile B C A) q := by
  obtain ⟨ha, ht⟩ := pivot_below (profile B C A) q
  have fit : Fits B C (pivot (profile B C A) q) :=
    ⟨pivot_good (profile_good _ _ _) hq.1, below_trans ht hq.2⟩
  obtain ⟨S, hs, e⟩ := restrict_to fit ha
  obtain ⟨T, hst, et⟩ := extend hq (by rw [e]; exact ht)
  have g := profile_mono B C (le_inf hs hst)
  rw [e] at g
  have h := meet_bound B C A T
  rw [et, ← profile_size B C] at h
  have he := (below_eq g h).symm
  exact ⟨T, et, he, by rw [← profile_size B C, he]; rfl⟩

def loss (A T : Submodule K V) : ℤ := rk A - rk (A ⊓ T)

def Budget (A T : Submodule K V) (x y : ℤ) : Prop :=
  loss A T ≤ x ∧ loss T A ≤ y

theorem loss_nonneg (A T : Submodule K V) : 0 ≤ loss A T :=
  sub_nonneg.mpr (rk_mono inf_le_left)

theorem budget_iff (A B C : Submodule K V) (q : Shape) (x y : ℤ) :
    (∃ T, profile B C T = q ∧ Budget A T x y) ↔
    Fits B C q ∧ rk A - overlap (profile B C A) q ≤ x ∧
      size q - overlap (profile B C A) q ≤ y := by
  constructor
  · rintro ⟨T, rfl, h⟩
    refine ⟨profile_fits _ _ _, ?_⟩
    have := meet_bound B C A T
    simp only [Budget, loss, inf_comm T A, profile_size] at h ⊢
    omega
  · rintro ⟨hq, hx, hy⟩
    obtain ⟨T, ht, _, he⟩ := optimal_meet A hq
    rw [← ht, profile_size, ht] at hy
    exact ⟨T, ht, by simp only [Budget, loss, inf_comm T A, he]; exact ⟨hx, hy⟩⟩

end Junction
