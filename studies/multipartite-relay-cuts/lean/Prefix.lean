import Fabric

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V]

def uniform (I : Type) (h : ℝ) (hn : 0 ≤ h) : Quota I where
  bound i j := if i = j then 0 else h
  nonneg _ _ := by split <;> first | exact le_rfl | exact hn
  sym i j := by by_cases he : i = j <;> simp [he, Ne.symm]
  diag i := by simp

variable (G : Fabric I V)

def totalMass := ∑ i, mass G i
def bulk (U : Finset I) := ∑ i ∈ U, mass G i
def squares (U : Finset I) := ∑ i ∈ U, mass G i ^ 2
def room (U : Finset I) := (2*totalMass G*bulk G U - bulk G U ^ 2 - squares G U)/2
def excess (h : ℝ) (U : Finset I) := need (target G) U - h*room G U

def initial (k : I) := univ.filter (fun i => G.rate k ≤ G.rate i)

omit [Fintype V] in
theorem mem_initial (k i : I) : i ∈ initial G k ↔ G.rate k ≤ G.rate i := by
  simp [initial]

theorem double {h : ℝ} (hn : 0 ≤ h) (U : Finset I) :
    Cut (budget G (uniform I h hn)) U = h*room G U := by
  let p (i : I) := if i ∈ U then mass G i else 0
  have sp : ∑ i, p i = bulk G U := by simp [p,bulk]
  have sq : (∑ i, p i * mass G i) = squares G U := by
    simp [p,squares,ite_mul,sq]
  have eq (i j : I) :
      (if i ∈ U ∨ j ∈ U then budget G (uniform I h hn) i j / 2 else 0) =
        h/2 * (p i * mass G j + mass G i*p j - p i*p j -
          (if i = j then p i*mass G i else 0)) := by
    by_cases he : i = j
    · subst j
      by_cases hi : i ∈ U <;> simp [p,hi,budget_diag]
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
      simp [p,hi,hj,uniform,budget,he] <;> ring
  unfold Cut
  simp_rw [eq]
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,← sum_mul]
  simp only [sum_ite_eq,mem_univ,↓reduceIte,sp,sq]
  unfold room totalMass
  ring

theorem add_excess (h : ℝ) {i : I} {U : Finset I} (hi : i ∉ U) :
    excess G h (insert i U) = excess G h U +
      mass G i*(G.rate i+h*(bulk G U+mass G i-totalMass G)) := by
  simp only [excess,room,need,bulk,squares,sum_insert hi,target]
  ring

theorem exclude (h : ℝ) {U : Finset I} (hmax : ∀ W, excess G h W ≤ excess G h U)
    {i : I} (hi : i ∉ U) : G.rate i+h*(bulk G U+mass G i-totalMass G) ≤ 0 := by
  have e := hmax (insert i U)
  rw [add_excess _ h hi] at e
  exact nonpos_of_mul_nonpos_right (by linarith) (mass_pos G _)

theorem include_rate (h : ℝ) {U : Finset I} (hmax : ∀ W, excess G h W ≤ excess G h U)
    {i : I} (hi : i ∈ U) : 0 ≤ G.rate i+h*(bulk G U-totalMass G) := by
  have e := add_excess G h (notMem_erase i U)
  rw [insert_erase hi] at e
  have eb : bulk G (U.erase i) + mass G i = bulk G U := by
    unfold bulk
    exact sum_erase_add _ _ hi
  rw [eb] at e
  exact nonneg_of_mul_nonneg_right (by linarith [hmax (U.erase i)]) (mass_pos G _)


theorem ordering {h : ℝ} (hh : 0 < h) {U : Finset I}
    (hmax : ∀ W, excess G h W ≤ excess G h U) (hne : U.Nonempty) :
    ∃ k, U = initial G k := by
  obtain ⟨k,hk,hlo⟩ := exists_min_image U G.rate hne
  refine ⟨k,?_⟩
  ext i
  rw [mem_initial]
  constructor
  · exact fun he => hlo _ he
  · intro he
    by_contra hn
    linarith [exclude G h hmax hn,include_rate G h hmax hk,mul_pos hh (mass_pos G i)]

theorem zero_bound (h : ∀ k, need (target G) (initial G k) ≤ 0) (U : Finset I) :
    need (target G) U ≤ 0 := by
  rcases U.eq_empty_or_nonempty with he|hne
  · simp [he,need]
  obtain ⟨k,hk,hlo⟩ := exists_min_image U G.rate hne
  apply le_trans _ (h k)
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun i hi => (mem_initial G _ _).mpr (hlo _ hi)
  · exact fun i _ _ => mul_nonneg (mass_pos G i).le (G.rate_nonneg i)

theorem prefix_test {h : ℝ} (hn : 0 ≤ h) :
    Cuts (target G) (budget G (uniform I h hn)) ↔
    ∀ k, need (target G) (initial G k) ≤ h*room G (initial G k) := by
  unfold Cuts
  simp_rw [double G hn]
  constructor
  · exact fun e k => e _
  intro e U
  rcases hn.eq_or_lt with hz|hp
  · subst h
    simp only [zero_mul] at e ⊢
    exact zero_bound G e U
  obtain ⟨W,_,hw⟩ := exists_max_image univ (excess G h) ⟨U,mem_univ _⟩
  have hm : ∀ Z, excess G h Z ≤ excess G h W := fun Z => hw Z (mem_univ _)
  apply sub_nonpos.mp
  apply le_trans (hm U)
  rcases W.eq_empty_or_nonempty with he|hne
  · simp [he,excess,room,bulk,need,squares]
  obtain ⟨k,hk⟩ := ordering G hp hm hne
  rw [hk]
  exact sub_nonpos.mpr (e k)

end Relay
