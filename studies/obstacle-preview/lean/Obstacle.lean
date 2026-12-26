import Network

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

namespace Net
variable (G : Net ι)

def clip (l u f x : ι → ℝ) (i : ι) := min (u i) (max (l i) (f i + G.mix x i))

theorem available (l u f : ι → ℝ) : ∃ x, G.clip l u f x = x := by
  apply between (l := fun i => min (l i) (u i)) (u := u)
  · exact fun _ _ h i => min_le_min le_rfl
      (max_le_max le_rfl (add_le_add_right (G.mono h i) _))
  · exact fun i => le_min (min_le_right ..) ((min_le_left ..).trans (le_max_left ..))
  · exact fun i => min_le_left ..
  · exact fun i => min_le_right ..

def sol (l u f : ι → ℝ) := (G.available l u f).choose

theorem eqn (l u f : ι → ℝ) (i : ι) :
    G.sol l u f i = min (u i) (max (l i) (f i + G.mix (G.sol l u f) i)) :=
  congrFun (G.available l u f).choose_spec.symm i

variable {l u f g x : ι → ℝ}

theorem upper (l u f : ι → ℝ) : G.sol l u f ≤ u := by
  intro i
  rw [eqn]
  exact min_le_left ..

theorem lower (h : l ≤ u) (f : ι → ℝ) : l ≤ G.sol l u f := by
  intro i
  rw [eqn]
  exact le_min (h i) (le_max_left ..)

theorem above {i : ι} (h : l i < G.sol l u f i) :
    G.sol l u f i ≤ f i + G.mix (G.sol l u f) i := by
  have ht := (G.eqn l u f i).le.trans (min_le_right ..)
  exact (le_max_iff.mp ht).resolve_left h.not_ge

theorem below {i : ι} (h : G.sol l u f i < u i) :
    f i + G.mix (G.sol l u f) i ≤ G.sol l u f i := by
  have ht := (min_le_min_left (u i) (le_max_right (l i) (f i + G.mix (G.sol l u f) i))).trans
    (G.eqn l u f i).ge
  exact (min_le_iff.mp ht).resolve_left h.not_ge

theorem subsolution (h : l ≤ u) (hu : x ≤ u)
    (hx : ∀ i, l i < x i → x i ≤ f i + G.mix x i) : x ≤ G.sol l u f := by
  apply G.compare
  intro i hi
  linarith only [hx i ((G.lower h f i).trans_lt hi),G.below (hi.trans_le (hu i))]

theorem supersolution (hl : l ≤ x)
    (hx : ∀ i, x i < u i → f i + G.mix x i ≤ x i) : G.sol l u f ≤ x := by
  apply G.compare
  intro i hi
  linarith only [hx i (hi.trans_le (G.upper l u f i)),G.above ((hl i).trans_lt hi)]

theorem characterization (h : l ≤ u) : x = G.sol l u f ↔
    l ≤ x ∧ x ≤ u ∧ (∀ i, l i < x i → x i ≤ f i + G.mix x i) ∧
      (∀ i, x i < u i → f i + G.mix x i ≤ x i) := by
  constructor
  · rintro rfl
    exact ⟨G.lower h f,G.upper l u f,fun _ => G.above,fun _ => G.below⟩
  · rintro ⟨hl,hu,hx,hy⟩
    exact le_antisymm (G.subsolution h hu hx) (G.supersolution hl hy)

theorem ordered (h : l ≤ u) (hf : f ≤ g) : G.sol l u f ≤ G.sol l u g :=
  G.subsolution h (G.upper l u f) fun i hi =>
    (G.above hi).trans (add_le_add_left (hf i) _)

theorem translate (h : l ≤ u) (a : ι → ℝ) :
    G.sol l u f + a = G.sol (l+a) (u+a) (f+a-G.mix a) := by
  apply (G.characterization (fun i => add_le_add_left (h i) (a i))).mpr
  refine ⟨fun i => add_le_add_left (G.lower h f i) _,fun i => add_le_add_left
    (G.upper l u f i) _,?_,?_⟩
  · intro i hi
    rw [G.mix_add]
    simp only [Pi.add_apply,Pi.sub_apply] at hi ⊢
    linarith only [G.above (show l i < G.sol l u f i by linarith)]
  · intro i hi
    rw [G.mix_add]
    simp only [Pi.add_apply,Pi.sub_apply] at hi ⊢
    linarith only [G.below (show G.sol l u f i < u i by linarith)]

end Net
end Preview
