import Model

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {n : ℕ} {e p q : ℝ}

/-- Two probability pairs will work for every graph of this order. -/
def Small (n : ℕ) (e : ℝ) := 0 < e ∧ e ≤ 1/4 ∧ 3^n*e < (1/4:ℝ)^n

def eps (n : ℕ) := (1/4:ℝ)^n/(4*3^n)

theorem smallEps (n : ℕ) : Small n (eps n) := by
  have k : (1/4:ℝ)^n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have w : 1 ≤ (3:ℝ)^n := one_le_pow₀ (by norm_num)
  unfold Small eps
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith
  field_simp
  norm_num

theorem Small.first (h : Small n e) : Interior e (1/2) :=
  ⟨h.1,by norm_num,by linarith [h.2.1]⟩

theorem Small.second (h : Small n e) : Interior ((1-e)/2) e :=
  ⟨by linarith [h.2.1],h.1,by linarith [h.2.1]⟩

theorem Small.loss (h : Small n e) : 1/4 ≤ (1-e)/2 := by linarith [h.2.1]

theorem Small.upper (h : Small n e) : e ≤ 1 := by linarith [h.2.1]

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem validSplit (G : SimpleGraph V) (p q : ℝ) (P : Label V → Prop) [DecidablePred P] :
    prob G p q = (∑ c ∈ (valid G).filter P, weight p q c) +
      ∑ c ∈ (valid G).filter (fun c => ¬ P c), weight p q c :=
  (Finset.sum_filter_add_sum_filter_not (valid G) P _).symm

theorem unionBound {S : Finset (Label V)} (u : S ⊆ valid G) {a : ℝ}
    (z : 0 ≤ a) (t : ∀ c ∈ S, weight p q c ≤ a) :
    ∑ c ∈ S, weight p q c ≤ 3^(Fintype.card V) * a := by
  calc
    _ ≤ ∑ _ ∈ S, a := Finset.sum_le_sum t
    _ = (S.card:ℝ)*a := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ z
      exact_mod_cast (Finset.card_le_card u).trans (validCount G)

theorem labels {c : Label V} (h : Cover G c) {x : V} (z : c x=0) :
    G.degree x ≤ mult c 2 := by
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro y a
  rw [mem_neighborFinset] at a
  have b := h x y a
  rw [z] at b
  simp at b
  simp [show c y=2 by omega]

end
end FRel
