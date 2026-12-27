import Spectrum
/-! Quantity identification and inverse realization. An arbitrary sequence
of proposed knot positions is tested by local equations and rank counts. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

theorem level_iff (hu : Under a (k+1) w) :
    level a k w = t ↔ (low a t).card ≤ k ∧ ((k:ℝ)+1)*t - deficit a t = w := by
  constructor
  · rintro rfl
    exact ⟨low_count hu,level_eq hu⟩
  · rintro ⟨h,he⟩
    have hl := level_eq hu
    rcases le_total (level a k w) t with ht | ht
    · linarith only [ht,hl,he,deficit_slope a ht h]
    · linarith only [ht,hl,he,deficit_slope a ht (low_count hu)]

theorem same_envelope (hb : Profile β) (hg : Profile γ) :
    (∀ t, envelope a β t = envelope x γ t) ↔
      ∀ k < Fintype.card ι, height a β k = height x γ k := by
  constructor
  · intro h k hk
    have hs (j : ℕ) (hj : j ≤ Fintype.card ι) : tail a β j = tail x γ j :=
      le_antisymm ((envelope_order hb).mp (fun t => (h t).ge) j hj)
        ((envelope_order hg).mp (fun t => (h t).le) j hj)
    linarith only [hs k hk.le,hs _ hk,tail_step a β hk,tail_step x γ hk]
  · intro h t
    have hs (j : ℕ) (hj : j ≤ Fintype.card ι) : tail a β j = tail x γ j := by
      rw [tail_sum a β hb hj,tail_sum x γ hg hj]
      exact sum_congr rfl fun _ hi => h _ ((mem_range.mp hi).trans_le hj)
    exact le_antisymm ((envelope_order hg).mpr (fun k hk => (hs k hk).ge) t)
      ((envelope_order hb).mpr (fun k hk => (hs k hk).le) t)

def balance (a : ι → ℝ) (k : ℕ) (t : ℝ) := (k:ℝ) * t - deficit a t

def recover (a : ι → ℝ) (σ : ℕ → ℝ) (k : ℕ) :=
  (if k+1 < Fintype.card ι then balance a (k+1) (σ (k+1)) else total a) -
    balance a (k+1) (σ k)

theorem height_balance (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) :
    balance a (k+1) (height a β k) = tail a β (k+1) + quota β k := by
  unfold balance
  push_cast
  exact level_eq (post_under a hb hk)

theorem pre_balance (a : ι → ℝ) (hb : Profile β) (hk : k < Fintype.card ι) :
    (if k+1 < Fintype.card ι then balance a (k+1) (height a β (k+1)) else total a) =
    tail a β (k+1) + quota β (k+1) := by
  split
  · exact height_eq a hb ‹_›
  · rw [show k+1 = Fintype.card ι by omega,tail_top,sub_add_cancel]

theorem inverse_knots (a : ι → ℝ) (hb : Profile β) (σ : ℕ → ℝ) :
    (∀ k < Fintype.card ι, height a β k = σ k) ↔
    ∀ k < Fintype.card ι, (low a (σ k)).card ≤ k ∧ recover a σ k = β k := by
  constructor
  · intro h k hk
    rw [← h k hk,recover,← h k hk]
    refine ⟨height_count a hb hk,?_⟩
    have he : (if k+1 < Fintype.card ι then balance a (k+1) (σ (k+1)) else total a) =
        tail a β (k+1) + quota β (k+1) := by
      rw [← pre_balance a hb hk]
      split
      · rw [h _ ‹_›]
      · rfl
    rw [he,height_balance a hb hk,quota_succ]
    ring
  · intro h
    suffices ∀ k ≤ Fintype.card ι, k < Fintype.card ι → height a β k = σ k from
      fun k hk => this k hk.le hk
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => intros;omega
    | of_succ k hk ih =>
      intro _
      obtain ⟨hc,he⟩ := h k hk
      apply (level_iff (post_under a hb hk)).mpr
      refine ⟨hc,?_⟩
      unfold recover at he
      have hu : (if k+1 < Fintype.card ι then balance a (k+1) (σ (k+1)) else total a) =
          tail a β (k+1) + quota β (k+1) := by
        rw [← pre_balance a hb hk]
        split
        · rw [ih ‹_›]
        · rfl
      rw [hu,quota_succ,balance] at he
      push_cast at he
      linarith only [he]

theorem identify_profile (hb : Profile β) (hg : Profile γ)
    (h : ∀ t, envelope a β t = envelope a γ t) (hk : k < Fintype.card ι) :
    β k = γ k := by
  have hu := ((inverse_knots a hb _).mp ((same_envelope hb hg).mp h) k hk).2
  have hv := ((inverse_knots a hg (height a γ)).mp (fun _ _ => rfl) k hk).2
  exact hu.symm.trans hv

theorem identify_reserves (hb : Profile β) :
    (∀ t, envelope a β t = envelope x β t) ↔
      total a = total x ∧ ∀ k < Fintype.card ι,
        (low x (height a β k)).card ≤ k ∧
        deficit a (height a β k) = deficit x (height a β k) := by
  constructor
  · intro h
    have ht := (same_envelope hb hb).mp h
    have hs (j : ℕ) (hj : j ≤ Fintype.card ι) : tail a β j = tail x β j := by
      rw [tail_sum a β hb hj,tail_sum x β hb hj]
      exact sum_congr rfl fun _ hi => ht _ ((mem_range.mp hi).trans_le hj)
    have hu := hs _ le_rfl
    rw [tail_top,tail_top] at hu
    refine ⟨by linarith only [hu],fun k hk => ?_⟩
    have hv := height_eq a hb hk
    rw [hs k hk.le,ht k hk] at hv
    rw [ht k hk]
    exact ⟨height_count x hb hk,by linarith only [hv,height_eq x hb hk]⟩
  · rintro ⟨h,hc⟩ t
    apply Eq.symm
    refine (same_envelope hb hb).mpr ((inverse_knots x hb (height a β)).mpr ?_) t
    intro k hk
    refine ⟨(hc k hk).1,?_⟩
    rw [← ((inverse_knots a hb (height a β)).mp (fun _ _ => rfl) k hk).2]
    unfold recover balance
    rw [(hc k hk).2,h]
    split
    · rw [(hc _ ‹_›).2]
    · rfl

theorem hinge_sum (a : ι → ℝ) (hb : Profile β) (t : ℝ) :
    envelope a β t =
      ∑ i ∈ range (Fintype.card ι), max 0 (t - height a β i) := by
  obtain ⟨k,hk,hlo,hhi⟩ : ∃ k ≤ Fintype.card ι, (∀ i < k, height a β i ≤ t) ∧
      ∀ i < Fintype.card ι, k ≤ i → t ≤ height a β i := by
    by_cases h : ∃ j < Fintype.card ι, t ≤ height a β j
    · let j := Nat.find h
      obtain ⟨hj,hj'⟩ := Nat.find_spec h
      refine ⟨j,hj.le,fun i hi => ?_,fun i hi hji => hj'.trans (height_order a hb hji hi)⟩
      exact le_of_not_ge (fun ht => Nat.find_min h hi ⟨hi.trans hj,ht⟩)
    · push Not at h
      exact ⟨_,le_rfl,fun _ h' => (h _ h').le,by intros;omega⟩
  rw [exposed a hb hk hlo hhi,piece_sum a hb t hk]
  have hu : ∀ i ∈ range (Fintype.card ι), i ∉ range k → max 0 (t-height a β i) = 0 :=
    fun i hi ho => max_eq_left (sub_nonpos.mpr (hhi i (mem_range.mp hi)
      (not_lt.mp (mt mem_range.mpr ho))))
  rw [← sum_subset (range_mono hk) hu]
  exact sum_congr rfl fun _ h => (max_eq_right (sub_nonneg.mpr (hlo _ (mem_range.mp h)))).symm

end Reserve
