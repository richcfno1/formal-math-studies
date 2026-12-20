import Repetition.Bounds
import Intermediate.Verified

/-!
The intermediate threshold on every alphabet of size at least two.
The construction and the finite obstructions meet here. No statement
about the weak or ordinary threshold is required for the proof.
-/
namespace Repetition

/-- A single cutoff works at the non-strict endpoint. -/
theorem endpoint (n : ℕ) (hn : 2 ≤ n) :
    Intermediate n (PlusFree (intermediateValue n)) := by
  let a := if n = 2 then 7 else Threshold.num n
  let b := if n = 2 then 3 else Threshold.den n
  have hb : 0 < b := by
    unfold b Threshold.den
    repeat' first | omega | split
  have eq : intermediateValue n = (a : ℝ)/b := by
    by_cases two : n = 2
    · subst n
      norm_num [intermediateValue,a,b]
    · simp only [intermediateValue,a,b,ite_eq_right two,ordinary_ratio n hn]
  rw [eq]
  exact (eventually_iff (endpoint_length_iff (a:=a) (by omega : 0 < n) hb)).mpr
    (_root_.Intermediate.endpoint n hn)

/-- Every strict bound above the endpoint works, and no smaller one does. -/
theorem strict_iff (n : ℕ) (hn : 2 ≤ n) (β : ℝ) :
    Intermediate n (Strict β) ↔ intermediateValue n < β := by
  refine ⟨necessary hn, fun lt => ?_⟩
  obtain ⟨N,h⟩ := endpoint n hn
  exact ⟨N,fun m hm => relax lt (h m hm)⟩

theorem intermediateBounds_eq (n : ℕ) (hn : 2 ≤ n) :
    intermediateBounds n = Set.Ioi (intermediateValue n) := by
  ext β
  constructor
  · exact fun h => (strict_iff n hn β).mp h.2
  · intro lt
    have h := (strict_iff n hn β).mpr lt
    exact ⟨intermediate_gt h,h⟩

/-- The exact intermediate threshold, defined by an infimum in ℝ. -/
theorem intermediate_threshold (n : ℕ) (hn : 2 ≤ n) :
    CRTI n = intermediateValue n := by
  unfold CRTI
  rw [intermediateBounds_eq n hn,csInf_Ioi]

/-- The same number is attained as a minimum if equality is allowed. -/
theorem sharp_endpoint (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {β : ℝ | Intermediate n (PlusFree β)} (CRTI n) := by
  rw [intermediate_threshold n hn]
  refine ⟨endpoint n hn,?_⟩
  intro β h
  apply le_of_not_gt
  intro lt
  obtain ⟨N,h⟩ := h
  have impossible : Intermediate n (Strict (intermediateValue n)) :=
    ⟨N,fun m hm => relax lt (h m hm)⟩
  exact lt_irrefl _ (necessary hn impossible)

end Repetition
