import Extrema
import Secular

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

variable {y b : Fin n → ℝ} {d : ℕ → ℝ} {z e t : ℝ}

/-- One common support point of comparable rules fixes every observation. -/
theorem shared_rigidity (hL : 0 ≤ L) (hx : Rule L U m x a) (hy : Rule L U p y b)
    (h : Alt n m p) (i j : Fin n) (hs : x i = y j) :
    (∀ k, k < 2*n → m k = p k) ∧ x = y ∧ a = b := by
  have he : ∀ k, k < 2*n → m k = p k := by
    by_contra! hd
    rcases lt_or_ge j i with hji | hij
    · exact (node_gap hL hx hy h hd j i hji).ne hs.symm
    · exact ((node_lt hL hx hy h hd i).trans_le (hy.mono.monotone hij)).ne hs
  exact ⟨he, rule_unique hL hx hy he⟩

/-- The sign of this function determines which corner first reaches z.
The rational formula is used only away from the center nodes. -/
def response (x a : Fin n → ℝ) (t z : ℝ) : ℝ :=
  (t+z) * kernel x (fun i => (x i - z) * a i) t

theorem secular_pair (hx : Rule L U m x a) (hz : ∀ i, x i ≠ z) (e t : ℝ) :
    (momentMatrix n (lower z (low m (budget e t)))).det *
      (momentMatrix n (lower z (high m (budget e t)))).det =
    (momentMatrix n (lower z m)).det^2 * (1 - (e * response x a t z)^2) := by
  have hflip : high m (budget e t) = low m (budget (-e) t) := by
    ext
    unfold high low budget
    ring
  rw [hflip, secular hx hz, secular hx hz]
  unfold response
  ring

theorem target_test (hL : 0 ≤ L) (hx : Rule L U m x a) (hz : ∀ i, x i ≠ z)
    (he : 0 ≤ e) (ht : 0 ≤ t) (hr : Robust n L U m (budget e t)) :
    Hit n L U m (budget e t) z ↔ 1 ≤ e * |response x a t z| := by
  have hd : ∀ k, k < 2*n → 0 ≤ budget e t k := fun k _ => mul_nonneg he (pow_nonneg ht k)
  have hdet : (momentMatrix n (lower z m)).det ≠ 0 :=
    fun h => (det_lower_zero hx z |>.mp h).elim fun i hi => hz i hi
  have hl (a b : ℝ) (ha : 0 < a) : a*b ≤ 0 ↔ b ≤ 0 := by
    exact ⟨fun h => le_of_not_gt (fun hb => h.not_gt (mul_pos ha hb)),
      mul_nonpos_of_nonneg_of_nonpos ha.le⟩
  rw [support_test hL hd hr, secular_pair hx hz,
    hl _ _ (sq_pos_of_ne_zero hdet), sub_nonpos,
    ← sq_abs (e * response x a t z), abs_mul, abs_of_nonneg he]
  have ha := mul_nonneg he (abs_nonneg (response x a t z))
  constructor <;> intro h <;> nlinarith only [ha, h]

theorem budget_mono {r : ℝ} (her : e ≤ r) (ht : 0 ≤ t) (hp : Box n m (budget e t) p) :
    Box n m (budget r t) p :=
  fun k hk => (hp k hk).trans (mul_le_mul_of_nonneg_right her (pow_nonneg ht k))

theorem signed_mem (m : ℕ → ℝ) (s : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Box n m (budget |s| t) (low m (budget s t)) := by
  intro k _
  simp [low, budget, abs_mul, abs_pow, abs_of_nonneg ht]

/-- Once a robust box reaches the target, there is a unique best rule.
All observations at the minimum budget are forced, including their signs. -/
theorem nearest (hL : 0 ≤ L) (hx : Rule L U m x a) (hz : ∀ i, x i ≠ z)
    (he : 0 ≤ e) (ht : 0 ≤ t) (hr : Robust n L U m (budget e t))
    (hh : Hit n L U m (budget e t) z) :
    let s := (response x a t z)⁻¹
    response x a t z ≠ 0 ∧ |s| ≤ e ∧
    (∀ r : ℝ, 0 ≤ r → (Hit n L U m (budget r t) z ↔ |s| ≤ r)) ∧
    ∃ u c : Fin n → ℝ, Rule L U (low m (budget s t)) u c ∧ (∃ i, u i = z) ∧
      ∀ (p : ℕ → ℝ) (v g : Fin n → ℝ), Box n m (budget |s| t) p →
        Rule L U p v g → (∃ j, v j = z) →
        (∀ k, k < 2*n → p k = m k + s * (-t)^k) ∧ v = u ∧ g = c := by
  intro s
  have h1 := (target_test hL hx hz he ht hr).mp hh
  have hnz : response x a t z ≠ 0 := by
    intro h
    norm_num [h] at h1
  have equiv (r : ℝ) : |s| ≤ r ↔ 1 ≤ r * |response x a t z| := by
    unfold s
    rw [abs_inv, ← one_div, div_le_iff₀ (abs_pos.mpr hnz)]
  have hs := (equiv e).mpr h1
  have hb := signed_mem m s ht n
  obtain ⟨u, c, hu⟩ := hr _ (budget_mono hs ht hb)
  have heq : s * response x a t z = 1 := inv_mul_cancel₀ hnz
  have hz' : ∃ i, u i = z := by
    apply (det_lower_zero hu z).mp
    rw [secular hx hz, mul_assoc, ← response, heq, sub_self, mul_zero]
  obtain ⟨i, hi⟩ := hz'
  refine ⟨hnz, hs, ?_, u, c, hu, ⟨i, hi⟩, ?_⟩
  · intro r hpos
    constructor
    · intro hh'
      rcases le_total e r with hr' | hr'
      · exact hs.trans hr'
      have hsmall : Robust n L U m (budget r t) := fun p h => hr p (budget_mono hr' ht h)
      exact (equiv r).mpr ((target_test hL hx hz hpos ht hsmall).mp hh')
    · exact fun h => ⟨_, u, c, i, budget_mono h ht hb, hu, hi⟩
  · rintro p v g hp hv ⟨j, hj⟩
    have hfix : (∀ k, k < 2*n → p k = low m (budget s t) k) ∧ v = u ∧ g = c := by
      rcases le_total 0 s with hs' | hs'
      · rw [abs_of_nonneg hs'] at hp
        obtain ⟨hobs, he₁, he₂⟩ :=
          shared_rigidity hL hu hv (box_alt.mp hp).1 i j (hi.trans hj.symm)
        exact ⟨fun k hk => (hobs k hk).symm, he₁.symm, he₂.symm⟩
      · have he' : high m (budget |s| t) = low m (budget s t) := by
          ext
          rw [abs_of_nonpos hs']
          unfold low high budget
          ring
        have ho := (box_alt.mp hp).2
        rw [he'] at ho
        exact shared_rigidity hL hv hu ho j i (hj.trans hi.symm)
    refine ⟨?_, hfix.2⟩
    intro k hk
    rw [hfix.1 k hk, low, budget, neg_pow]
    ring

end Prony
