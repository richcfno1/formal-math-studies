import Sharp

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Witness

open Clock Grid

def pair : Bank Bool where
  r i := if i then 1 else 0
  pos i := by cases i <;> norm_num

def roundTrip : Setup Bool where
  R := pair
  p := 0
  x := 0
  l i := if i then -2 else 0
  u i := if i then 2 else 0
  a := -2
  b := 2
  cs := List.replicate 2 ⟨2,2,by norm_num,by norm_num⟩
  hr i := by
    cases i
    · exact ⟨0,by simp [pair]⟩
    exact ⟨1,by simp [pair]⟩
  hp _ := ⟨0,by simp⟩
  hx := ⟨0,by simp⟩
  hl i := by
    cases i
    · exact ⟨0,by simp⟩
    exact ⟨-2,by norm_num⟩
  hu i := by
    cases i
    · exact ⟨0,by simp⟩
    exact ⟨2,by norm_num⟩
  hc := by
    intro c hc
    simp at hc
    subst c
    exact ⟨⟨2,by norm_num⟩,⟨2,by norm_num⟩⟩

theorem zero_readout (p : Bool → ℝ) (b : ℝ) : pair.step p b false = b := by
  simp [Bank.step,pair]

theorem hard_budget :
    (∃ w, roundTrip.ok w ∧ travel 0 w = 3 ∧ pair.run 0 w true = 1/2) ∧
    (∀ v ∈ roundTrip.candidates, travel 0 v ≤ 3 → pair.run 0 v true = 0) := by
  constructor
  · refine ⟨[(3:ℝ)/2,0],?_,fractional.2.1,?_⟩
    · refine ⟨.move ?_ (.move ?_ .stop),?_,?_,?_⟩
      · norm_num [roundTrip,allows]
      · norm_num [roundTrip,allows]
      · norm_num [roundTrip]
      · intro i
        cases i <;> norm_num [roundTrip,pair,Bank.cons,Bank.nil,Bank.step]
      intro i
      cases i <;> norm_num [roundTrip,pair,Bank.cons,Bank.nil,Bank.step]
    norm_num [pair,Bank.cons,Bank.nil,Bank.step]
  intro v hv hb
  have he := roundTrip.valid hv
  have hn : v.length = 2 := roundTrip.length_ok he
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hn
  have h₁ : 0 ≤ pair.run 0 [a,b] false := he.2.2.1 false
  have h₂ : pair.run 0 [a,b] false ≤ 0 := he.2.2.2 false
  have h := le_antisymm h₂ h₁
  rw [Bank.cons,Bank.cons,Bank.nil,zero_readout] at h
  subst b
  have ha := fractional.1 a (roundTrip.integral_word hv a (by simp)) hb
  exact ha

end Witness
end Memory
