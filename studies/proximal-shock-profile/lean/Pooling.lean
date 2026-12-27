import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A weighted pool-adjacent-violators certificate from minimum prefix means. -/

namespace Prox
noncomputable section

structure Request where
  a : ℝ
  radius : ℝ
  pos : 0 < a
  nn : 0 ≤ radius

def duration (L : List Request) := (L.map Request.a).sum
def half (L : List Request) := (L.map Request.radius).sum / 2

/-- Each original budget is twice the product of an effective time h and
the fitted level t. Keeping both fields avoids dividing by a zero level. -/
structure Step where
  a : ℝ
  h : ℝ
  t : ℝ
  pos : 0 < a
  hn : 0 ≤ h
  tn : 0 ≤ t

def request (u : Step) : Request :=
  ⟨u.a, 2 * u.h * u.t, u.pos, mul_nonneg (by linarith [u.hn]) u.tn⟩

/-- r is the current effective time surplus and b the preceding level.
The surplus stays nonnegative, ends at zero, and vanishes at every strict rise. -/
def Fits (r b : ℝ) : List Step → Prop
  | [] => r = 0
  | u :: S => b ≤ u.t ∧ 0 ≤ r + u.h - u.a ∧ (b = u.t ∨ r = 0) ∧
      Fits (r + u.h - u.a) u.t S

def cost (S : List Step) := (S.map fun u => u.a * u.t ^ 2).sum

def Eligible (b : ℝ) (L : List Request) :=
  ∀ U V, L = U ++ V → b * duration U ≤ half U

theorem duration_append (L M : List Request) :
    duration (L ++ M) = duration L + duration M := by simp [duration]

theorem half_append (L M : List Request) : half (L ++ M) = half L + half M := by
  simp [half, add_div]

theorem duration_pos {L : List Request} (h : L ≠ []) : 0 < duration L := by
  cases L with
  | nil => contradiction
  | cons u L =>
    rw [duration, List.map_cons, List.sum_cons]
    exact add_pos_of_pos_of_nonneg u.pos
      (List.sum_nonneg fun _ hm => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
        exact v.pos.le)

theorem half_nonneg (L : List Request) : 0 ≤ half L := by
  apply div_nonneg _ (by norm_num)
  exact List.sum_nonneg fun _ hm => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
    exact u.nn

theorem smallest_prefix (L : List Request) (hne : L ≠ []) :
    ∃ U V t, L = U ++ V ∧ U ≠ [] ∧ t * duration U = half U ∧ Eligible t L := by
  let I := Finset.Icc 1 L.length
  have hlong : 1 ≤ L.length := List.length_pos_iff.mpr hne
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image I
    (fun j => half (L.take j) / duration (L.take j))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hlong⟩⟩
  have hu : L.take k ≠ [] := by
    rw [Ne, List.take_eq_nil_iff]
    exact not_or.mpr ⟨(show 0 < k from (Finset.mem_Icc.mp hk).1).ne', hne⟩
  refine ⟨L.take k, L.drop k, half (L.take k) / duration (L.take k),
    (L.take_append_drop k).symm, hu, div_mul_cancel₀ _ (duration_pos hu).ne', ?_⟩
  intro U V he
  by_cases hz : U = []
  · simp [hz, duration, half]
  have hj : U.length ∈ I := Finset.mem_Icc.mpr
    ⟨List.length_pos_iff.mpr hz, by rw [he, List.length_append]; omega⟩
  have hm := hmin U.length hj
  have htake : L.take U.length = U := by rw [he, List.take_left]
  rw [htake] at hm
  exact (le_div_iff₀ (duration_pos hz)).mp hm

theorem fits_start {t b : ℝ} {S : List Step} (h : Fits 0 t S) (hb : b ≤ t) :
    Fits 0 b S := by
  cases S with
  | nil => rfl
  | cons u S =>
    rw [Fits] at h
    exact ⟨hb.trans h.1, h.2.1, Or.inr rfl, h.2.2.2⟩

theorem piece (L : List Request) (t r : ℝ) (ht : 0 ≤ t)
    (h₁ : ∀ U V, L = U ++ V → t * duration U ≤ t * r + half U)
    (h₂ : t * duration L = t * r + half L)
    (hz : t = 0 → r = 0) (T : List Step) (hT : Fits 0 t T) :
    ∃ S : List Step, S.map request = L ∧ Fits r t (S ++ T) ∧ cost S = duration L * t ^ 2 := by
  induction L generalizing r with
  | nil =>
    have he : r = 0 := by
      simp only [duration, half, List.map_nil, List.sum_nil, zero_div, add_zero, mul_zero] at h₂
      exact (mul_eq_zero.mp h₂.symm).elim hz id
    exact ⟨[], rfl, he.symm ▸ hT, by simp [cost, duration]⟩
  | cons u L ih =>
    let h := if t = 0 then u.a else u.radius / 2 / t
    have hn : 0 ≤ h := by
      unfold h
      split
      · exact u.pos.le
      exact div_nonneg (div_nonneg u.nn (by norm_num)) ht
    have hh : t * h = u.radius / 2 := by
      unfold h
      split
      next he =>
        rw [he, zero_mul] at h₂
        have hp := half_nonneg L
        simp only [half, List.map_cons, List.sum_cons, add_div] at h₂ hp
        rw [he, zero_mul]
        linarith [u.nn]
      next he => exact mul_div_cancel₀ _ he
    have hz' : t = 0 → r + h - u.a = 0 := by
      intro he
      simp [h, he, hz he]
    have hr' : 0 ≤ r + h - u.a := by
      rcases ht.eq_or_lt with he | he
      · exact (hz' he.symm).ge
      apply le_of_mul_le_mul_left _ he
      have hi := h₁ [u] L rfl
      simp only [duration, half, List.map_cons, List.map_nil, List.sum_nil,
        List.sum_cons, add_zero] at hi
      linarith
    have h₁' (U V) (he : L = U ++ V) :
        t * duration U ≤ t * (r + h - u.a) + half U := by
      have hi := h₁ (u :: U) V (by rw [he]; rfl)
      simp only [duration, half, List.map_cons, List.sum_cons, add_div] at hi ⊢
      linarith
    have h₂' : t * duration L = t * (r + h - u.a) + half L := by
      simp only [duration, half, List.map_cons, List.sum_cons, add_div] at h₂ ⊢
      linarith
    obtain ⟨S, hS, hf, hv⟩ := ih _ h₁' h₂' hz'
    let w : Step := ⟨u.a, h, t, u.pos, hn, ht⟩
    have hw : request w = u := by
      have hb : 2 * h * t = u.radius := by linarith
      simp only [request, w, hb]
    refine ⟨w :: S, by rw [List.map_cons, hw, hS], ⟨le_rfl, hr', Or.inl rfl, hf⟩, ?_⟩
    simp only [cost, duration, w, List.map_cons, List.sum_cons, add_mul] at hv ⊢
    rw [hv]

theorem pool (L : List Request) (b : ℝ) (hb : 0 ≤ b) (hL : Eligible b L) :
    ∃ S : List Step, S.map request = L ∧ Fits 0 b S := by
  by_cases he : L = []
  · exact ⟨[], he.symm, rfl⟩
  obtain ⟨U, V, t, hUV, hu, ha, ht⟩ := smallest_prefix L he
  have hbt := le_of_mul_le_mul_right ((hL U V hUV).trans_eq ha.symm) (duration_pos hu)
  have hv : Eligible t V := by
    intro X Y h
    have hi := ht (U ++ X) Y (by rw [hUV, h, List.append_assoc])
    rw [duration_append, half_append] at hi
    linarith
  have hd : V.length < L.length := by
    rw [hUV, List.length_append]
    have := List.length_pos_iff.mpr hu
    omega
  obtain ⟨T, hT, hf⟩ := pool V t (hb.trans hbt) hv
  obtain ⟨S, hS, hg, _⟩ := piece U t 0 (hb.trans hbt)
    (fun X Y h => by simpa using ht X (Y ++ V) (by rw [hUV, h, List.append_assoc]))
    (by simpa using ha) (fun _ => rfl) T hf
  exact ⟨S ++ T, by rw [List.map_append, hS, hT, hUV], fits_start hg hbt⟩
termination_by L.length

theorem calibrate (L : List Request) :
    ∃ S : List Step, S.map request = L ∧ Fits 0 0 S :=
  pool L 0 le_rfl fun U _ _ => by rw [zero_mul]; exact half_nonneg U

/-- Evaluate the dual score on the raw list. Length and order are checked by
the caller. The slope variable fits half the radius per unit step. -/
def score : List Request → List ℝ → ℝ
  | u :: L, z :: Z => u.radius * z - u.a * z ^ 2 + score L Z
  | _, _ => 0

def distance : List Step → List ℝ → ℝ
  | u :: S, z :: Z => u.a * (z - u.t) ^ 2 + distance S Z
  | _, _ => 0

def Ordered (b : ℝ) : List ℝ → Prop
  | [] => True
  | z :: Z => b ≤ z ∧ Ordered z Z

theorem fits_order {r b : ℝ} {S : List Step} (hs : Fits r b S) :
    Ordered b (S.map Step.t) := by
  induction S generalizing r b with
  | nil => trivial
  | cons u S ih =>
    rw [Fits] at hs
    exact ⟨hs.1, ih hs.2.2.2⟩

theorem fits_score {r b : ℝ} {S : List Step} (hs : Fits r b S) :
    score (S.map request) (S.map Step.t) + 2 * r * b ^ 2 = cost S := by
  induction S generalizing r b with
  | nil => rw [Fits] at hs; simp [hs, score, cost]
  | cons u S ih =>
    rw [Fits] at hs
    have h := ih hs.2.2.2
    simp only [cost, List.map_cons, List.sum_cons, score, request] at h ⊢
    rcases hs.2.2.1 with h₁ | h₁ <;> subst_vars <;> linarith only [h]

/-- The majorization inequality includes a squared distance to the fitted curve. -/
theorem score_stability {r b d : ℝ} {S : List Step} {Z : List ℝ}
    (hs : Fits r b S) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hz : Ordered d Z) (hl : Z.length = S.length) :
    score (S.map request) Z + distance S Z + 2 * r * b * d ≤ cost S := by
  induction S generalizing r b d Z with
  | nil =>
    rw [Fits] at hs
    simp [hs, score, cost, distance]
  | cons u S ih =>
    cases Z with
    | nil => simp at hl
    | cons z Z =>
      rw [Fits] at hs
      rw [Ordered] at hz
      have h := ih hs.2.2.2 hs.2.1 u.tn hz.2 (by simpa using hl)
      have he : r * b = r * u.t := by
        rcases hs.2.2.1 with he | he
        · rw [he]
        · simp [he]
      simp only [cost, distance, List.map_cons, List.sum_cons, score, request] at h ⊢
      linarith only [h, mul_le_mul_of_nonneg_left hz.1 (mul_nonneg hr hb),
        congrArg (fun a : ℝ => a * z) he]

theorem distance_nonneg (S : List Step) (Z : List ℝ) : 0 ≤ distance S Z := by
  induction S generalizing Z with
  | nil => exact le_rfl
  | cons u S ih =>
    cases Z with
    | nil => exact le_rfl
    | cons z Z => exact add_nonneg (mul_nonneg u.pos.le (sq_nonneg _)) (ih Z)

theorem distance_zero {S : List Step} {Z : List ℝ} (hl : Z.length = S.length)
    (h : distance S Z = 0) : Z = S.map Step.t := by
  induction S generalizing Z with
  | nil => simpa using hl
  | cons u S ih =>
    cases Z with
    | nil => simp at hl
    | cons z Z =>
      rw [distance] at h
      have h₁ : u.a * (z - u.t) ^ 2 = 0 :=
        le_antisymm (by linarith [distance_nonneg S Z]) (mul_nonneg u.pos.le (sq_nonneg _))
      have he := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₁).resolve_left u.pos.ne'))
      rw [List.map_cons, he, ih (Z := Z) (by simpa using hl) (by linarith)]

end
end Prox
