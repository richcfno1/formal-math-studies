import Switch

noncomputable section
namespace Lump
open Finset

variable {S : Type} [Fintype S] (M : Chain S)

def mass (b : Bool) := ∑ i, M.μ i * gate M b i

def mean (b : Bool) (f : S → ℝ) := (∑ i, M.μ i * gate M b i * f i) / mass M b

def residual (s : ℝ) (i : S) := hit M s i - mean M (M.bit i) (hit M s)

def gram (s t : ℝ) := ∑ i, M.μ i * residual M s i * residual M t i

def energy := gram M 1 1

/-- Observable discrepancy between two-step prediction and the Markov prediction. -/
def defect (s t : ℝ) :=
  ∑ b : Bool, (word M true [(s,b),(t,true)] -
    word M true [(s,b)] * word M b [(t,true)] / word M b [])

theorem mass_pos (b : Bool) : 0 < mass M b := by
  obtain ⟨j,hj⟩ := M.onto b
  apply sum_pos'
  · intro i _
    unfold gate
    split <;> simp [le_of_lt (M.pos i)]
  · exact ⟨j,mem_univ _,by simp [gate, hj, M.pos]⟩

theorem center (b : Bool) (f : S → ℝ) :
    (∑ i, M.μ i * gate M b i * f i) = mass M b * mean M b f := by
  rw [mean, mul_div_cancel₀ _ (mass_pos M b).ne']

theorem start (b : Bool) : word M b [] = mass M b := by
  simp [word, predict, mass]

theorem pair (b : Bool) (t : ℝ) :
    word M b [(t,true)] = ∑ i, M.μ i * gate M b i * hit M t i := by
  simp [word, predict, hit]

theorem backward (b : Bool) (s : ℝ) (l : Trace) :
    word M true ((s,b)::l) =
      ∑ i, M.μ i * gate M b i * hit M (-s) i * predict M l i := by
  simp only [word, predict, hit, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  linear_combination gate M true i * gate M b j * predict M l j * reverse M s i j

theorem covariance (s t : ℝ) (b : Bool) :
    word M true [(s,b),(t,true)] - word M true [(s,b)] * word M b [(t,true)] /
      word M b [] = ∑ i, M.μ i * gate M b i * residual M (-s) i * residual M t i := by
  rw [backward, backward, pair, start]
  simp only [predict, mul_one]
  have e : (∑ i, M.μ i * gate M b i * residual M (-s) i * residual M t i) =
      ∑ i, M.μ i * gate M b i * (hit M (-s) i - mean M b (hit M (-s))) *
        (hit M t i - mean M b (hit M t)) := by
    apply sum_congr rfl
    intro i _
    by_cases h : M.bit i = b <;> simp [residual, h, gate]
  rw [e]
  set u := mean M b (hit M (-s))
  set v := mean M b (hit M t)
  have e' : (∑ i, M.μ i * gate M b i * (hit M (-s) i - u) * (hit M t i - v)) =
      (∑ i, M.μ i * gate M b i * hit M (-s) i * hit M t i) -
        (∑ i, M.μ i * gate M b i * hit M (-s) i) * v -
        (∑ i, M.μ i * gate M b i * hit M t i) * u + mass M b * (u*v) := by
    simp only [mass, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [e', center M b (hit M t), center M b (hit M (-s))]
  change _ - mass M b * u * (mass M b * v) / mass M b = _ - mass M b * u * v -
    mass M b * v * u + mass M b * (u*v)
  have hn := (mass_pos M b).ne'
  field_simp
  unfold hit
  ring

theorem observable (s t : ℝ) : defect M s t = gram M (-s) t := by
  unfold defect gram
  simp_rw [covariance M s t]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases h : M.bit i <;> simp [gate, h]

theorem detect {T : Type} [Fintype T] {N : Chain T} {R : ℝ → ℝ → Prop}
    (h : Indistinguishable M N R) {s t : ℝ} (hst : Can R s t) :
    defect M s t = defect N s t := by
  apply sum_congr rfl
  intro b _
  rw [h _ _ (show legal R [(s,b),(t,true)] from ⟨hst, hst.2.1⟩),
    h _ _ (show legal R [(s,b)] from hst.1), h _ _ (show legal R [(t,true)] from hst.2.1),
    h _ _ (show legal R [] from trivial)]


theorem residual_zero (s : ℝ) (h : ∀ i j, M.bit i = M.bit j → hit M s i = hit M s j)
    (i : S) : residual M s i = 0 := by
  apply sub_eq_zero.mpr
  unfold mean
  apply (eq_div_iff (mass_pos M _).ne').mpr
  rw [mass, mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : M.bit j = M.bit i
  · rw [h j i e]
    ring
  · simp [gate, e]

theorem energy_zero : energy M = 0 ↔ Lumpable M := by
  constructor
  · intro e
    have h (j : S) (_ : j ∈ univ) : 0 ≤ M.μ j * residual M 1 j * residual M 1 j := by
      rw [mul_assoc]
      exact mul_nonneg (M.pos _).le (mul_self_nonneg _)
    have hz (i : S) := (sum_eq_zero_iff_of_nonneg h).mp e i (mem_univ i)
    have z (i : S) : hit M 1 i = mean M (M.bit i) (hit M 1) := by
      apply sub_eq_zero.mp
      change residual M 1 i = 0
      simpa [(M.pos i).ne'] using hz i
    intro i j eij
    rw [z i, z j, eij]
  · intro h
    unfold energy gram
    exact sum_eq_zero fun i _ => by rw [residual_zero M 1 h, mul_zero]

end Lump
