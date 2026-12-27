import Play

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Bank
variable (R : Bank ι)

theorem flip {p : ι → ℝ} (h : R.regular p) : R.regular (-p) := by
  intro i j
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact h j i

variable [Fintype ι]

def hull (l : ι → ℝ) (i : ι) :=
  Finset.univ.sup' ⟨i,Finset.mem_univ i⟩ (fun j => l j - |R.r j - R.r i|)

theorem basic (l : ι → ℝ) (i j : ι) : l j - |R.r j - R.r i| ≤ R.hull l i :=
  Finset.le_sup' (fun k => l k - |R.r k - R.r i|) (Finset.mem_univ j)

theorem major (l : ι → ℝ) : l ≤ R.hull l :=
  fun i => by simpa using R.basic l i i

theorem hull_regular (l : ι → ℝ) : R.regular (R.hull l) := by
  intro i j
  apply sub_le_iff_le_add.mpr
  apply Finset.sup'_le
  intro k _
  linarith only [R.basic l j k, abs_sub_le (R.r k) (R.r i) (R.r j)]

theorem least {p l : ι → ℝ} (h : R.regular p) (hl : l ≤ p) : R.hull l ≤ p := by
  intro i
  apply Finset.sup'_le
  intro j _
  linarith only [hl j,h j i]

def consistent (l u : ι → ℝ) : Prop :=
  ∀ i j, l i - u j ≤ |R.r i - R.r j|

omit [Fintype ι] in
theorem necessity {l u p : ι → ℝ} (hp : R.regular p) (hl : l ≤ p) (hu : p ≤ u) :
    R.consistent l u :=
  fun i j => (sub_le_sub (hl i) (hu j)).trans (hp i j)

theorem tight {l u : ι → ℝ} (h : R.consistent l u) : R.hull l ≤ -R.hull (-u) := by
  intro i
  apply Finset.sup'_le
  intro j _
  rw [Pi.neg_apply,le_neg]
  apply Finset.sup'_le
  intro k _
  simp only [Pi.neg_apply]
  have hh := abs_sub_le (R.r j) (R.r i) (R.r k)
  rw [abs_sub_comm (R.r i) (R.r k)] at hh
  linarith only [hh,h j k]

def tighten {l u : ι → ℝ} (h : R.consistent l u) : R.Tube :=
  ⟨R.hull l,-R.hull (-u),R.tight h,R.hull_regular l,R.flip (R.hull_regular (-u))⟩

theorem tighten_iff {l u p : ι → ℝ} (h : R.consistent l u) (hp : R.regular p) :
    (R.tighten h).l ≤ p ∧ p ≤ (R.tighten h).u ↔ l ≤ p ∧ p ≤ u := by
  constructor
  · rintro ⟨hl,hu⟩
    refine ⟨(R.major l).trans hl,hu.trans ?_⟩
    intro i
    change -R.hull (-u) i ≤ u i
    have hh : -u i ≤ R.hull (-u) i := R.major (-u) i
    linarith
  · rintro ⟨hl,hu⟩
    have hh := R.least (R.flip hp) (show -u ≤ -p from fun i => neg_le_neg (hu i))
    refine ⟨R.least hp hl,?_⟩
    intro i
    change p i ≤ -R.hull (-u) i
    have ht : R.hull (-u) i ≤ -p i := hh i
    linarith

end Bank
end Memory
