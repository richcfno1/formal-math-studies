import Forward

/-! An extremal polyhedral objective. One new coordinate supplies
the increment in squared fitted level at a rise. -/

namespace Prox
noncomputable section

variable {ι : Type} [Fintype ι]

def liftVec (z : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => z
  | some i => x i

def hinge (F : (ι → ℝ) → ℝ) (d : ℝ) (y : Option ι → ℝ) :=
  F (fun i => y (some i)) + d * max (y none) 0

def Nice (F : (ι → ℝ) → ℝ) := (∀ x, ∃ g, Supports F x g) ∧ Minimum F 0 ∧ F 0 = 0

theorem hinge_support {F : (ι → ℝ) → ℝ} {x g : ι → ℝ} {z d : ℝ}
    (hx : Supports F x g) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    Supports (hinge F d) (liftVec z x) (liftVec d g) := by
  intro y
  have ht := hx (fun i => y (some i))
  simp only [hinge, liftVec, dot, Fintype.sum_option, Pi.sub_apply, max_eq_left hz] at ht ⊢
  linarith only [ht, mul_le_mul_of_nonneg_left (le_max_left (y none) 0) hd]

theorem hinge_nice {F : (ι → ℝ) → ℝ} {d : ℝ} (h : Nice F) (hd : 0 ≤ d) :
    Nice (hinge F d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := h.1 (fun i => x (some i))
    rcases le_total 0 (x none) with hx | hx
    · refine ⟨liftVec d g, ?_⟩
      have he : x = liftVec (x none) (fun i => x (some i)) := by
        funext i; cases i <;> rfl
      rw [he]
      exact hinge_support hg hx hd
    · refine ⟨liftVec 0 g, ?_⟩
      intro y
      have ht := hg (fun i => y (some i))
      simp only [hinge, liftVec, dot, Fintype.sum_option, Pi.sub_apply,
        max_eq_right hx, mul_zero, zero_mul, zero_add, add_zero] at ht ⊢
      exact ht.trans (le_add_of_nonneg_right
        (mul_nonneg hd (le_max_right (y none) _)))
  · intro y
    simp only [hinge, Pi.zero_apply, max_self, mul_zero, add_zero]
    exact (h.2.1 _).trans (le_add_of_nonneg_right (mul_nonneg hd (le_max_right _ _)))
  · simp only [hinge, Pi.zero_apply, max_self, mul_zero, add_zero]
    exact h.2.2

def time (S : List Step) := (S.map Step.a).sum

/-- The background slope b has already used up b² of the squared
fitted level. The run in the remaining coordinates uses the difference. -/
def Scaled (b : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : List Step → List (Move ι) → Prop
  | [], [] => True
  | u :: S, w :: M => Supports F w.y w.g ∧
      sq (shock u.a x w.y w.g) = (2 * u.h) ^ 2 * (u.t ^ 2 - b ^ 2) ∧
      Scaled b F w.y S M
  | _, _ => False

theorem scaled_run {F : (ι → ℝ) → ℝ} {S : List Step} {M : List (Move ι)} {x : ι → ℝ}
    (h : Scaled 0 F x S M) : Run F x (S.map request) M := by
  induction S generalizing x M with
  | nil => cases M <;> trivial
  | cons u S ih =>
    cases M with
    | nil => contradiction
    | cons w M =>
      rw [Scaled] at h
      refine ⟨h.1, ?_, ih h.2.2⟩
      simp [request, h.2.1, mul_pow]

theorem lift_shock (u : Step) (z d : ℝ) (x y g : ι → ℝ) :
    sq (shock u.a (liftVec z x) (liftVec (z + (2 * u.h - u.a) * d) y) (liftVec d g)) =
      (2 * u.h) ^ 2 * d ^ 2 + sq (shock u.a x y g) := by
  simp only [sq, shock, Fintype.sum_option, liftVec]
  ring

/-- A scalar coordinate advances by (2h-a)d. Nonnegative surplus
keeps it on the correct side of the hinge even during exact steps. -/
theorem lift_run {F : (ι → ℝ) → ℝ} {b c r z d : ℝ} {S : List Step} {M : List (Move ι)}
    {x : ι → ℝ} (h : Scaled c F x S M) (hr : 0 ≤ r) (hz : 2 * r * d ≤ z)
    (hd : 0 ≤ d) (he : d ^ 2 = c ^ 2 - b ^ 2) {l : ℝ} (hs : Fits r l S) :
    ∃ N, Scaled b (hinge F d) (liftVec z x) S N ∧
      hinge F d (finish (liftVec z x) N) =
        F (finish x M) + d * z + (time S - 2 * r) * d ^ 2 := by
  induction S generalizing M x z r l with
  | nil =>
    rw [Fits] at hs
    subst r
    cases M with
    | nil =>
      refine ⟨[], trivial, ?_⟩
      have h₀ : 0 ≤ z := by simpa using hz
      simp [finish, hinge, liftVec, max_eq_left h₀, time]
    | cons => contradiction
  | cons u S ih =>
    cases M with
    | nil => contradiction
    | cons w M =>
      rw [Fits] at hs
      rw [Scaled] at h
      let z' := z + (2 * u.h - u.a) * d
      have hz' : 2 * (r + u.h - u.a) * d ≤ z' := by
        unfold z'
        linarith only [hz, mul_nonneg u.pos.le hd]
      have hp : 0 ≤ z' := le_trans (mul_nonneg (by linarith [hs.2.1]) hd) hz'
      obtain ⟨N, hn, hv⟩ := ih h.2.2 hs.2.1 hz' hs.2.2.2
      refine ⟨⟨liftVec z' w.y, liftVec d w.g⟩ :: N,
        ⟨hinge_support h.1 hp hd, ?_, hn⟩, ?_⟩
      · dsimp only [z']
        rw [lift_shock, h.2.1, he]
        ring
      · simp only [finish, hv, time, List.map_cons, List.sum_cons, z'] at hv ⊢
        linarith

theorem build (S : List Step) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hs : Fits r b S) :
    ∃ (ι : Type) (_ : Fintype ι) (F : (ι → ℝ) → ℝ) (M : List (Move ι)),
      Nice F ∧ Scaled b F 0 S M ∧ F (finish 0 M) = cost S - time S * b ^ 2 := by
  induction S generalizing b r with
  | nil =>
    refine ⟨Empty, inferInstance, fun _ => 0, [], ⟨?_, fun _ => le_rfl, rfl⟩, trivial, ?_⟩
    · intro x
      exact ⟨0, fun y => by simp [dot]⟩
    · simp [cost, time]
  | cons u S ih =>
    rw [Fits] at hs
    obtain ⟨ι, inst, F, M, hn, hm, hf⟩ := ih u.tn hs.2.1 hs.2.2.2
    let d := Real.sqrt (u.t ^ 2 - b ^ 2)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have he : d ^ 2 = u.t ^ 2 - b ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hb hs.1 2))
    have hz : 2 * r * d ≤ 0 := by
      rcases hs.2.2.1 with h | h
      · simp [d, h]
      · simp [h]
    have hm' : Scaled u.t F 0 (u :: S) (⟨0, 0⟩ :: M) := by
      refine ⟨minimum_support hn.2.1, ?_, hm⟩
      simp [sq, shock]
    obtain ⟨N, ht, hv⟩ := lift_run hm' hr hz hd he
      (show Fits r b (u :: S) from hs)
    have hzero : liftVec 0 (0 : ι → ℝ) = 0 := by funext i; cases i <;> rfl
    rw [hzero] at ht hv
    refine ⟨Option ι, inferInstance, hinge F d, N, hinge_nice hn hd, ht, ?_⟩
    have hh : 2 * r * d ^ 2 = 0 := by
      have hi : 2 * r * d = 0 := le_antisymm hz (by positivity)
      rw [pow_two, ← mul_assoc, hi, zero_mul]
    rw [hv, finish, hf]
    rw [he] at hh ⊢
    simp only [cost, time, List.map_cons, List.sum_cons]
    linarith only [hh]

end
end Prox
