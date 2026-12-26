import Extremal
import Classes
import StarsBars

/-!
At the first possible degree, identify classes by their prices. In the special
range they form a disjoint union of sets of labelled weak compositions.
-/
namespace Bundle
open Finset

def peaks (n m r : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc 1 n) ×ˢ (Icc 1 m)).filter fun x =>
    r + 1 ≤ x.1 * x.2 ∧ (n-x.1)*(m-x.2) = gain n m r

def defect (r : ℤ) (x : ℤ × ℤ) : ℤ := x.1 * x.2 - (r + 1)

abbrev Patterns (V : Type) [Fintype V] (m r : ℤ) :=
  (x : ↥(peaks (Fintype.card V) m r)) × Weak V (defect r x.val)

abbrev Winners {V : Type} [Fintype V] (G : SimpleGraph V) (m r : ℤ) :=
  {c : V → ℤ // ∃ D, RankGE G m D r ∧ degree D = bound (Fintype.card V) m r ∧ price m D = c}

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m n r : ℤ}

theorem mem_peaks {x : ℤ × ℤ} :
    x ∈ peaks n m r ↔ Fits n m r x.1 x.2 ∧ (n-x.1)*(m-x.2) = gain n m r := by
  simp only [peaks, mem_filter, mem_product, mem_Icc, Fits]
  tauto

def patternPrice (a : Patterns V m r) (i : V) : ℤ := a.1.val.2 - a.2.val i

theorem pattern_data (hr : 0 ≤ r) (hg : 0 < gain (Fintype.card V) m r)
    (a : Patterns V m r) :
    (∀ i, 1 ≤ patternPrice a i ∧ patternPrice a i ≤ a.1.val.2) ∧
    shortfall (patternPrice a) a.1.val.2 = defect r a.1.val ∧
    degree (patternPrice a) = Fintype.card V * a.1.val.2 - defect r a.1.val := by
  obtain ⟨hf,he⟩ := mem_peaks.mp a.1.property
  have ht : defect r a.1.val < a.1.val.2 := (small_defect hr hg hf he).2
  have hs := a.2.property.2
  have hu (i : V) := a.2.property.1 i
  have hc (i : V) : 1 ≤ patternPrice a i ∧ patternPrice a i ≤ a.1.val.2 := by
    have hi := single_le_sum (f := a.2.val) (fun j _ => hu j) (mem_univ i)
    have := hu i
    unfold patternPrice
    omega
  have hsf : shortfall (patternPrice a) a.1.val.2 = defect r a.1.val := by
    refine Eq.trans ?_ hs
    apply sum_congr rfl
    intro i _
    have := hu i
    unfold patternPrice
    omega
  refine ⟨hc,hsf,?_⟩
  rw [split_price _ a.1.val.2, surplus_zero.mpr (fun i => (hc i).2), add_zero, hsf]

theorem pattern_degree (hr : 0 ≤ r) (hg : 0 < gain (Fintype.card V) m r)
    (a : Patterns V m r) :
    m * (a.1.val.1 - 1) + degree (patternPrice a) - Fintype.card V =
    bound (Fintype.card V) m r := by
  have he := (mem_peaks.mp a.1.property).2
  rw [(pattern_data hr hg a).2.2, bound, ← he, defect]
  ring

/-- The total price recovers the width. Positive area then recovers the height. -/
theorem pattern_injective (hm : 1 ≤ m) (hr : 0 ≤ r) (hg : 0 < gain (Fintype.card V) m r) :
    Function.Injective (patternPrice (V := V) (m := m) (r := r)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ huv
  have h₁ := pattern_degree hr hg ⟨a,u⟩
  have h₂ := pattern_degree hr hg ⟨b,v⟩
  rw [huv] at h₁
  have hw : m * (a.val.1 - 1) = m * (b.val.1 - 1) := by
    dsimp only at h₁ h₂
    omega
  have hp : a.val.1 = b.val.1 := by
    have := mul_left_cancel₀ (show m ≠ 0 by omega) hw
    omega
  have ha := (mem_peaks.mp a.property).2
  have hb := (mem_peaks.mp b.property).2
  have hne : (Fintype.card V : ℤ) - b.val.1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hb
    omega
  rw [hp] at ha
  have ht : a.val.2 = b.val.2 := by
    have := mul_left_cancel₀ hne (ha.trans hb.symm)
    omega
  have hab : a = b := Subtype.ext (Prod.ext hp ht)
  subst b
  have huv' : u = v := by
    apply Subtype.ext
    funext i
    have hi := congrFun huv i
    simp only [patternPrice] at hi
    omega
  rw [huv']

variable [DecidableEq V] [Nonempty V]

theorem classify (hm : 1 ≤ m) (hr : 0 ≤ r) (hG : G.IsTree)
    (hg : 0 < gain (Fintype.card V) m r) (c : V → ℤ) :
    (∃ D, RankGE G m D r ∧ degree D = bound (Fintype.card V) m r ∧ price m D = c) ↔
    ∃ a : Patterns V m r, patternPrice a = c := by
  constructor
  · rintro ⟨D,hD,hd,rfl⟩
    obtain ⟨t,hf,he,hc,hs⟩ := sharp_prices hm hr (free_of_rank hm hD) hd hg
    let a : ↥(peaks (Fintype.card V) m r) :=
      ⟨(quota m D,t), mem_peaks.mpr ⟨hf,he⟩⟩
    have hu : ∑ i, (t - price m D i) = defect r a.val := by
      have heq : ∑ i, (t - price m D i) = shortfall (price m D) t :=
        sum_congr rfl fun i _ => (max_eq_right (sub_nonneg.mpr (hc i))).symm
      rw [heq]
      change _ = quota m D * t - (r + 1)
      unfold Score at hs
      omega
    refine ⟨⟨a, ⟨fun i => t - price m D i, fun i => sub_nonneg.mpr (hc i), hu⟩⟩, ?_⟩
    funext i
    change t - (t - price m D i) = _
    omega
  · rintro ⟨a,rfl⟩
    obtain ⟨hf,he⟩ := mem_peaks.mp a.1.property
    obtain ⟨hc,hs,_⟩ := pattern_data hr hg a
    obtain ⟨D,h,hd,hc'⟩ := realize hm hf he _ hc hs
    exact ⟨D,rank_of_free hm hG h,hd,hc'⟩

noncomputable def winnerEquiv (hm : 1 ≤ m) (hr : 0 ≤ r) (hG : G.IsTree)
    (hg : 0 < gain (Fintype.card V) m r) : Patterns V m r ≃ Winners G m r := by
  let f : Patterns V m r → Winners G m r :=
    fun a => ⟨patternPrice a, (classify hm hr hG hg _).mpr ⟨a,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · exact fun _ _ h => pattern_injective hm hr hg (congrArg Subtype.val h)
  · intro c
    obtain ⟨a,ha⟩ := (classify hm hr hG hg c.val).mp c.property
    exact ⟨a,Subtype.ext ha⟩

/-- A finite sum, including every tied rectangle exactly once. -/
def specialCount (n : ℕ) (m r : ℤ) : ℕ :=
  ∑ x ∈ peaks n m r, (n + (defect r x).toNat - 1).choose (defect r x).toNat

theorem count_special (hm : 1 ≤ m) (hr : 0 ≤ r) (hG : G.IsTree)
    (hg : 0 < gain (Fintype.card V) m r) :
    Nat.card (Winners G m r) = specialCount (Fintype.card V) m r := by
  rw [← Nat.card_congr (winnerEquiv hm hr hG hg)]
  unfold Patterns specialCount
  rw [Nat.card_sigma, ← sum_attach (peaks (Fintype.card V) m r)]
  apply sum_congr rfl
  intro x _
  have hf := (mem_peaks.mp x.property).1
  exact weak_count V _ (sub_nonneg.mpr hf.2.2.2.2)

theorem count_tail (hm : 1 ≤ m) (hG : G.IsTree)
    (hg : gain (Fintype.card V) m r = 0) :
    Nat.card (Winners G m r) = m.toNat ^ (Fintype.card V - 1) := by
  let d := bound (Fintype.card V) m r
  have h : Winners G m r = Prices V m d := by
    unfold Winners Prices
    congr 1
    funext c
    apply propext
    constructor
    · rintro ⟨D,_,hd,hc⟩
      exact ⟨D,hd,hc⟩
    · rintro ⟨D,hd,hc⟩
      refine ⟨D,rank_of_free hm hG (free_of_score hm hm le_rfl ?_),hd,hc⟩
      rw [score_top hm, hd]
      unfold d bound
      omega
  rw [h, price_count hm]

end Bundle
