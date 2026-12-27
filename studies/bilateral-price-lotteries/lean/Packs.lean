import Paths

/-! With prices fixed, intervals ask for lower bounds on probability.
A disjoint sequence of requests yields a certificate against a law. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}

def span (p : ℕ → ℝ) (i j : ℕ) : ℝ := p (j+1) - p i

structure Claim (p : ℕ → ℝ) (R : ℝ) (i j : ℕ) (v : ℝ) : Prop where
  lt : i < j
  span_pos : 0 < span p i j
  pos : 0 < v
  bound : R ≤ (1-v) * span p i j

inductive Pack (p : ℕ → ℝ) (R : ℝ) : ℕ → ℕ → ℝ → Prop
  | nil : Pack p R 0 0 0
  | add {i j k t x y} (w : Pack p R i t x) (hij : i ≤ j) (c : Claim p R j k y) :
      Pack p R k (t+1) (x+y)

def Short (m : ℕ) (p : ℕ → ℝ) (R : ℝ) (b : ℕ) : Prop :=
  ∀ ⦃i t x⦄, i ≤ m → t ≤ b → Pack p R i t x → x ≤ 1

def AllPacks (m : ℕ) (p : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ ⦃i t x⦄, i ≤ m → Pack p R i t x → x ≤ 1

def Gaps (m : ℕ) (p : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ i ≤ m, p (i+1) - p i ≤ R

def Reweight (m : ℕ) (p : ℕ → ℝ) (R : ℝ) : Prop := ∃ q, Grid m q ∧ Cap m p q R

variable {x y : ℝ} {t : ℕ}

theorem claim_of_large (hij : i < j) (hr : 0 < R) (he : R < span p i j) :
    Claim p R i j (1-R/span p i j) := by
  have hp := hr.trans he
  exact ⟨hij,hp,sub_pos.mpr ((div_lt_one hp).mpr he),by
    rw [sub_sub_cancel,div_mul_cancel₀ _ hp.ne']⟩

theorem Claim.force (c : Claim p R i j y) (h : Cuts m p q R) (hj : j ≤ m) :
    q i + y ≤ q j := by
  have hh := h i (j+1) (by have := c.lt;omega) (by omega)
  rw [miss,Nat.add_sub_cancel] at hh
  have hx : 1-q j + q i ≤ 1-y := by
    apply le_of_mul_le_mul_right _ c.span_pos
    rw [mul_comm]
    exact hh.trans c.bound
  linarith

theorem Pack.le (w : Pack p R i t x) (h : Cuts m p q R) (hq : Grid m q)
    (hi : i ≤ m) : x ≤ q i := by
  induction w with
  | nil => exact hq.zero.ge
  | @add i j k t x y w hij c ih =>
    have := c.lt
    exact (add_le_add_left ((ih (by omega)).trans (hq.mono hij (by omega))) _).trans
      (c.force h hi)

theorem Reweight.test (hp : Grid (m+1) p) (h : Reweight m p R) :
    1/4 < R ∧ Gaps m p R ∧ AllPacks m p R := by
  obtain ⟨q,hq,hc⟩ := h
  have c := hc.cuts hp hq
  refine ⟨c.strict hp hq,?_,fun _ _ _ hi w => (w.le c hq hi).trans (hq.le_one hi)⟩
  intro i hi
  have hh := c i (i+1) (Nat.lt_succ_self i) (by omega)
  simpa only [miss,Nat.add_sub_cancel,sub_add_cancel,mul_one] using hh

def asks (p : ℕ → ℝ) (R : ℝ) (i : ℕ) : Set ℝ := {x | ∃ j ≤ i, ∃ t, Pack p R j t x}

def requiredMass (m : ℕ) (p : ℕ → ℝ) (R : ℝ) (i : ℕ) : ℝ :=
  if i = m then 1 else sSup (asks p R i)

theorem zero_ask (p : ℕ → ℝ) (R : ℝ) (i : ℕ) : 0 ∈ asks p R i :=
  ⟨0,Nat.zero_le _,0,.nil⟩

theorem AllPacks.bdd (h : AllPacks m p R) (hi : i ≤ m) : BddAbove (asks p R i) := by
  refine ⟨1,?_⟩
  rintro _ ⟨j,hj,t,w⟩
  exact h (hj.trans hi) w

theorem AllPacks.le (h : AllPacks m p R) (hi : i ≤ m) (hx : x ∈ asks p R i) :
    x ≤ requiredMass m p R i := by
  rw [requiredMass]
  split
  · obtain ⟨j,hj,t,w⟩ := hx
    exact h (hj.trans hi) w
  exact le_csSup (h.bdd hi) hx

theorem AllPacks.grid (h : AllPacks m p R) (hm : 0 < m) :
    Grid m (requiredMass m p R) := by
  constructor
  · apply le_antisymm _ (h.le (Nat.zero_le m) (zero_ask p R 0))
    rw [requiredMass,ite_eq_right (ne_of_lt hm)]
    apply csSup_le ⟨_,zero_ask p R 0⟩
    rintro x ⟨j,hj,t,w⟩
    cases w with
    | nil => exact le_rfl
    | add _ _ hc => exact False.elim (by have := hc.lt;omega)
  · simp [requiredMass]
  intro i j hij hj
  rcases hij.eq_or_lt with he|he
  · rw [he]
  rw [requiredMass,ite_eq_right (by omega : i ≠ m)]
  apply csSup_le ⟨_,zero_ask p R i⟩
  rintro x ⟨k,hk,t,w⟩
  exact h.le hj ⟨k,hk.trans hij,t,w⟩

theorem AllPacks.constraint (h : AllPacks m p R) (c : Claim p R i j y)
    (hj : j ≤ m) : requiredMass m p R i + y ≤ requiredMass m p R j := by
  have hil := c.lt
  rw [← le_sub_iff_add_le,requiredMass,ite_eq_right (by omega : i ≠ m)]
  apply csSup_le ⟨_,zero_ask p R i⟩
  rintro x ⟨k,hk,t,w⟩
  exact le_sub_iff_add_le.mpr (h.le hj ⟨j,le_rfl,t+1,w.add hk c⟩)

theorem AllPacks.cap (h : AllPacks m p R) (hp : Grid (m+1) p) (hm : 0 < m)
    (hr : 0 < R) (hg : Gaps m p R) : Cap m p (requiredMass m p R) R := by
  have hq := h.grid hm
  apply Cuts.cap _ hp hq
  intro i k hik hk
  cases k with
  | zero => omega
  | succ j =>
    have hj : j ≤ m := by omega
    rcases le_or_gt (span p i j) R with hs|hs
    · exact (mul_le_of_le_one_right (sub_nonneg.mpr (hp.mono hik.le hk))
        (hq.bounds hik hk).2).trans hs
    have hij : i < j := by
      by_contra! he
      have he' : i = j := by omega
      subst i
      exact hs.not_ge (hg j hj)
    have hc := claim_of_large hij hr hs
    have hu := h.constraint hc hj
    have ht : miss (requiredMass m p R) i (j+1) ≤ R/span p i j := by
      rw [miss,Nat.add_sub_cancel]
      linarith
    rw [mul_comm]
    exact (le_div_iff₀ hc.span_pos).mp ht

theorem reweight_iff (hm : 0 < m) (hp : Grid (m+1) p) :
    Reweight m p R ↔ 1/4 ≤ R ∧ Gaps m p R ∧ AllPacks m p R := by
  constructor
  · intro h
    have hh := h.test hp
    exact ⟨hh.1.le,hh.2⟩
  rintro ⟨hr,hg,h⟩
  exact ⟨_,h.grid hm,h.cap hp hm (by linarith) hg⟩

theorem least_mass (hp : Grid (m+1) p) (hq : Grid m q) (hc : Cap m p q R) (hi : i ≤ m) :
    requiredMass m p R i ≤ q i := by
  rw [requiredMass]
  split
  next he => exact he.symm ▸ hq.one.ge
  apply csSup_le ⟨_,zero_ask p R i⟩
  rintro x ⟨j,hj,t,w⟩
  exact (w.le (hc.cuts hp hq) hq (hj.trans hi)).trans (hq.mono hj hi)

end
end Trade
