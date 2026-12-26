import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

/-- The positive weights allow unscaled row sums to exceed one. -/
structure Net (ι : Type*) [Fintype ι] where
  K : ι → ι → ℝ
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  nonneg : ∀ i j, 0 ≤ K i j
  strict : ∀ i, (∑ j, K i j * w j) < w i

/- A monotone map with lower and upper barriers has an intervening fixed point. -/
omit [Fintype ι] in
theorem between {F : (ι → ℝ) → ι → ℝ} {l u : ι → ℝ} (hm : Monotone F)
    (hl : l ≤ F l) (hu : F u ≤ u) (hle : l ≤ u) : ∃ x, F x = x := by
  let S (i : ι) := {a : ℝ | ∃ y, y ≤ u ∧ y ≤ F y ∧ y i = a}
  let x := fun i => sSup (S i)
  have h₀ (i : ι) : (S i).Nonempty := ⟨l i,l,hle,hl,rfl⟩
  have h₁ (i : ι) : u i ∈ upperBounds (S i) := by
    rintro a ⟨y,hy,_,rfl⟩
    exact hy i
  have hx : x ≤ u := fun i => csSup_le (h₀ i) (h₁ i)
  have hs {y : ι → ℝ} (hy : y ≤ u) (he : y ≤ F y) : y ≤ x :=
    fun i => le_csSup ⟨u i,h₁ i⟩ (show y i ∈ S i from ⟨y,hy,he,rfl⟩)
  have h : x ≤ F x := by
    intro i
    apply csSup_le (h₀ i)
    rintro _ ⟨y,hy,he,rfl⟩
    exact (he i).trans (hm (hs hy he) i)
  exact ⟨x,le_antisymm (hs ((hm hx).trans hu) (hm h)) h⟩

namespace Net
variable (G : Net ι)

def mix (x : ι → ℝ) (i : ι) := ∑ j, G.K i j * x j

theorem mono : Monotone G.mix :=
  fun _ _ h i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (G.nonneg i j)

theorem mix_zero : G.mix 0 = 0 := by ext; simp [mix]

theorem mix_pos {x : ι → ℝ} (hx : 0 ≤ x) : 0 ≤ G.mix x :=
  G.mix_zero ▸ G.mono hx

theorem mix_sub (x y : ι → ℝ) : G.mix (x-y) = G.mix x - G.mix y := by
  ext
  simp [mix,mul_sub,Finset.sum_sub_distrib]

theorem mix_add (x y : ι → ℝ) : G.mix (x+y) = G.mix x + G.mix y := by
  ext
  simp [mix,mul_add,Finset.sum_add_distrib]

theorem mix_smul (a : ℝ) (x : ι → ℝ) : G.mix (a • x) = a • G.mix x := by
  ext i
  simp only [mix, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A one-sided maximum principle. Only positive surplus coordinates need a test. -/
theorem principle {x : ι → ℝ} (hx : ∀ i, 0 < x i → x i ≤ G.mix x i) : x ≤ 0 := by
  intro i
  by_contra! h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => x k / G.w k)
    ⟨i,Finset.mem_univ _⟩
  let t := x j / G.w j
  have ht : 0 < t := (div_pos h (G.pos i)).trans_le (hj i (Finset.mem_univ _))
  have hb : x ≤ t • G.w := fun k => (div_le_iff₀ (G.pos k)).mp (hj k (Finset.mem_univ _))
  have he : t * G.w j = x j := div_mul_cancel₀ _ (G.pos j).ne'
  have hp := hx j (he ▸ mul_pos ht (G.pos j))
  have hm := hp.trans (G.mono hb j)
  rw [mix_smul,Pi.smul_apply,smul_eq_mul] at hm
  exact (mul_lt_mul_of_pos_left (G.strict j) ht).not_ge (he.le.trans hm)

theorem compare {x y : ι → ℝ} (h : ∀ i, y i < x i →
    x i - y i ≤ G.mix x i - G.mix y i) : x ≤ y := by
  have hd : x-y ≤ 0 := by
    apply G.principle
    rw [mix_sub]
    exact fun i hi => h i (sub_pos.mp hi)
  exact fun i => sub_nonpos.mp (hd i)

end Net
end Preview
