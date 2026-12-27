import Probes

/-! The exact information content of one-room and two-room probes. -/
namespace Rent
open Finset

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {A B : V → V → ℤ} {p : V → ℤ} {d : ℤ}

def ProbesAgree (A B : V → V → ℤ) (p : V → ℤ) (d : ℤ) : Prop :=
  ∀ i j h, 1 ≤ h → h ≤ d →
    (response A p (paired i j h) = response A p (ask i h) ↔
     response B p (paired i j h) = response B p (ask i h))

/-- Equality bits through the inclusive slack bound suffice, even when
the largest bound never gives a free response. -/
theorem identify (ha : Closed A) (hb : Closed B) (hpa : Supports A p) (hpb : Supports B p)
    (hda : ∀ i j, slack A p i j ≤ d) (hdb : ∀ i j, slack B p i j ≤ d) :
    ProbesAgree A B p d ↔ A = B := by
  refine ⟨fun h => ?_, fun h => by subst B; intro i j u _ _; rfl⟩
  funext i j
  have he (u : ℤ) (hu : 1 ≤ u) (hud : u ≤ d) :
      slack A p i j < u ↔ slack B p i j < u := by
    have := h i j u hu hud
    rwa [free_probe ha hpa _ _ _ (by omega), free_probe hb hpb _ _ _ (by omega)] at this
  have hn := slack_nn hpa i j
  have hn' := slack_nn hpb i j
  have hd := hda i j
  have hd' := hdb i j
  have hs : slack A p i j = slack B p i j := by
    rcases lt_trichotomy (slack A p i j) (slack B p i j) with hlt|heq|hlt
    · exact False.elim (lt_irrefl _ ((he _ (by omega) hd').mp hlt))
    · exact heq
    · exact False.elim (lt_irrefl _ ((he _ (by omega) hd).mpr hlt))
  unfold slack at hs
  omega

/-- Identification is up to the exact equivalence relation of having the
same set of supporting prices, even on unclosed input matrices. -/
theorem recover (hza : ∀ i, A i i = 0) (hzb : ∀ i, B i i = 0)
    (hpa : Supports A p) (hpb : Supports B p)
    (hda : ∀ i j, slack A p i j ≤ d) (hdb : ∀ i j, slack B p i j ≤ d) :
    ProbesAgree (close A) (close B) p d ↔ ∀ x, Supports A x ↔ Supports B x := by
  have ha := close_valid hza (close_nonneg hpa)
  have hb := close_valid hzb (close_nonneg hpb)
  have ht (C : V → V → ℤ) (i j : V) : slack (close C) p i j ≤ slack C p i j := by
    have : close C i j ≤ C i j := close_le C i j
    unfold slack
    omega
  rw [identify ha hb ((close_iff _).mpr hpa) ((close_iff _).mpr hpb)
    (fun i j => (ht A i j).trans (hda i j)) (fun i j => (ht B i j).trans (hdb i j))]
  constructor
  · intro he x
    rw [← close_iff (W := A), ← close_iff (W := B), he]
  · intro he
    funext i j
    apply le_antisymm
    · exact (intrinsic ha i j _).mp fun x hx =>
        (close_iff _).mpr ((he x).mp ((close_iff _).mp hx)) i j
    · exact (intrinsic hb i j _).mp fun x hx =>
        (close_iff _).mpr ((he x).mpr ((close_iff _).mp hx)) i j

def multiplicity (C : V → V → ℤ) (p : V → ℤ) (i : V) (s : ℤ) : ℤ :=
  ∑ j, if slack C p i j = s then 1 else 0

theorem unary_histogram (ha : Closed A) (hpa : Supports A p) (i : V) (s : ℤ)
    (hs : 1 ≤ s) :
    multiplicity A p i s =
    response A p (ask i (s+1)) + response A p (ask i (s-1)) - 2 * response A p (ask i s) := by
  rw [single_response ha hpa _ _ (by omega), single_response ha hpa _ _ (by omega),
    single_response ha hpa _ _ (by omega), mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split <;> omega

theorem unary_zero (ha : Closed A) (hpa : Supports A p) (i : V) :
    multiplicity A p i 0 = response A p (ask i 1) := by
  rw [single_response ha hpa _ _ (by decide)]
  apply sum_congr rfl
  intro j _
  have := slack_nn hpa i j
  split <;> omega

omit [Nonempty V] [DecidableEq V] in
theorem unary_group (hpa : Supports A p) (hda : ∀ i j, slack A p i j ≤ d)
    (i : V) (h : ℤ) :
    ∑ s ∈ Icc 0 d, multiplicity A p i s * max 0 (h-s) =
      ∑ j, max 0 (h - slack A p i j) := by
  unfold multiplicity
  simp only [sum_mul, ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [mem_Icc.mpr ⟨slack_nn hpa i j,hda i j⟩]

/-- A single adjustable floor sees just a row histogram. -/
theorem unary_iff (ha : Closed A) (hb : Closed B) (hpa : Supports A p) (hpb : Supports B p)
    (hda : ∀ i j, slack A p i j ≤ d) (hdb : ∀ i j, slack B p i j ≤ d)
    (i : V) :
    (∀ h, 0 ≤ h → h ≤ d+1 → response A p (ask i h) = response B p (ask i h)) ↔
    (∀ s, 0 ≤ s → s ≤ d → multiplicity A p i s = multiplicity B p i s) := by
  constructor
  · intro he s hs hsd
    by_cases hz : s = 0
    · subst s
      rw [unary_zero ha hpa,unary_zero hb hpb,he 1 (by omega) (by omega)]
    · rw [unary_histogram ha hpa _ _ (by omega), unary_histogram hb hpb _ _ (by omega),
        he (s+1) (by omega) (by omega), he (s-1) (by omega) (by omega),he s hs (by omega)]
  · intro he h hh _
    rw [single_response ha hpa _ _ hh,single_response hb hpb _ _ hh,
      ← unary_group hpa hda, ← unary_group hpb hdb]
    refine sum_congr rfl fun s hs => ?_
    rw [he s (mem_Icc.mp hs).1 (mem_Icc.mp hs).2]

end Rent
