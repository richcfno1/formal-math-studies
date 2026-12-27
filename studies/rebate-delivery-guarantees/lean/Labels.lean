import Regimes
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-! Binary-profile upper bounds for heterogeneous recipients. A rebate can be
an arbitrary function of the recipient's identity and the set of opponents
making high reports. The permutation average preserves every head test. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

abbrev Labels (n : ℕ) := Equiv.Perm (Fin n)
abbrev NamedRule := ℕ → Finset ℕ → ℝ

def label (σ : Labels n) (i : ℕ) : ℕ := if h : i < n then (σ ⟨i,h⟩).val else i

def pay (F : NamedRule) (σ : Labels n) (k i : ℕ) :=
  F (label σ i) (((range k).erase i).image (label σ))

structure Named (n m s : ℕ) (T : ℝ) (F : NamedRule) : Prop where
  nn : ∀ (σ : Labels n) k, k ≤ n → ∀ i < n, 0 ≤ pay F σ k i
  budget : ∀ (σ : Labels n) k, k ≤ n → ∑ i ∈ range n, pay F σ k i ≤ step k m
  kept : ∀ (σ : Labels n) k, k ≤ n → ∀ S, Survives n s S →
    T*step k m ≤ ∑ i ∈ S, pay F σ k i

theorem label_injective (σ : Labels n) : Function.Injective (label σ) := by
  intro i j h
  unfold label at h
  split at h <;> split at h
  · exact congrArg Fin.val (σ.injective (Fin.ext h))
  · omega
  · omega
  · exact h

theorem named_of_secure {T : ℝ} {F : Rule} (h : Secure n m s 1 T F) :
    ∃ f, Named n m s T f := by
  let f : NamedRule := fun _ S => F (step S.card)
  have he (σ : Labels n) (k i : ℕ) : pay f σ k i = issue F (step k) i := by
    rw [issue,erase_step,pay]
    unfold f
    rw [card_image_of_injective _ (label_injective σ)]
    by_cases hi : i < k
    · rw [card_erase_of_mem (mem_range.mpr hi),card_range,ite_eq_left hi]
    · rw [erase_eq_of_notMem (by simpa using hi),card_range,ite_eq_right hi]
  refine ⟨f,?_,?_,?_⟩
  · intro σ k hk i hi; rw [he]; exact h.nn _ (ranked_step hk) _ hi
  · intro σ k hk; simp_rw [he]
    simpa only [one_mul,amount] using h.budget _ (ranked_step hk)
  · intro σ k hk S hs; simp_rw [he]; exact h.paid _ (ranked_step hk) S hs

def exchange (i j x : ℕ) := if x = i then j else if x = j then i else x

theorem exchange_twice (i j x : ℕ) : exchange i j (exchange i j x) = x := by
  unfold exchange; split_ifs <;> omega

theorem exchange_label (σ : Labels n) {i j : ℕ} (hi : i < n) (hj : j < n) (x : ℕ) :
    label (σ * Equiv.swap ⟨i,hi⟩ ⟨j,hj⟩) x = label σ (exchange i j x) := by
  by_cases hx : x < n
  · rw [label,dite_eq_left hx,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
    simp only [Fin.mk.injEq,exchange]
    split_ifs <;> simp [label,hx,hi,hj]
  · simp [label,hx,exchange,show x ≠ i by omega,show x ≠ j by omega]

theorem pay_swap (F : NamedRule) (σ : Labels n) {i j : ℕ}
    (hi : i < n) (hj : j < n)
    (h : ∀ x, x ∈ (range k).erase i ↔ exchange i j x ∈ (range (j+1)).erase j) :
    pay F σ k i = pay F (σ * Equiv.swap ⟨i,hi⟩ ⟨j,hj⟩) (j+1) j := by
  rw [pay,pay,exchange_label,show exchange i j j = i by unfold exchange; split_ifs <;> omega]
  congr 1
  ext x
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(h a).mp ha,by rw [exchange_label,exchange_twice]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨exchange i j a,(h _).mpr (by rwa [exchange_twice]),(exchange_label σ hi hj a).symm⟩

def average (n : ℕ) (a : Labels n → ℝ) := (∑ σ, a σ) / Fintype.card (Labels n)
def pooled (n : ℕ) (F : NamedRule) (k : ℕ) :=
  average n fun σ => pay F σ k (k-1)

theorem avg_const (n : ℕ) (x : ℝ) : average n (fun _ => x) = x := by
  have h : (0:ℝ) < Fintype.card (Labels n) := by exact_mod_cast Fintype.card_pos
  simp only [average,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ h.ne'

theorem avg_mono {a b : Labels n → ℝ} (h : ∀ σ, a σ ≤ b σ) :
    average n a ≤ average n b :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (by positivity)

theorem avg_pay (F : NamedRule) {i : ℕ} (hi : i < n) (hk : k ≤ n) :
    average n (fun σ => pay F σ k i) =
      block k (pooled n F k) (pooled n F (k+1)) i := by
  rw [block]
  split
  next he =>
    have hj : k-1 < n := by omega
    rw [pooled,average,average]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (⟨i,hi⟩ : Fin n) ⟨k-1,hj⟩))
    intro σ
    have h := pay_swap (k := k) F σ hi hj (by
      intro x; simp only [mem_erase,mem_range,exchange]; split_ifs <;> omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  next he =>
    have hj : k < n := by omega
    rw [pooled,Nat.add_sub_cancel,average,average]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (⟨i,hi⟩ : Fin n) ⟨k,hj⟩))
    exact fun σ => pay_swap F σ hi hj (by
      intro x; simp only [mem_erase,mem_range,exchange]; split_ifs <;> omega)

theorem avg_range (F : NamedRule) (hs : s ≤ n) (hk : k ≤ n) :
    average n (fun σ => ∑ i ∈ range s, pay F σ k i) =
      ∑ i ∈ range s, block k (pooled n F k) (pooled n F (k+1)) i := by
  refine Eq.trans ?_ (sum_congr rfl fun i hi => avg_pay F ((mem_range.mp hi).trans_le hs) hk)
  simp only [average,div_eq_mul_inv,sum_mul]
  rw [sum_comm]

variable {F : NamedRule} {T : ℝ}

theorem pooled_nn (h : Named n m s T F) (hk : 0 < k) (hn : k ≤ n) :
    0 ≤ pooled n F k := by
  rw [pooled,← avg_const n 0]
  exact avg_mono fun σ => h.nn σ k hn (k-1) (by omega)

theorem pooled_budget (h : Named n m s T F) (hk : k ≤ n) :
    total n k (pooled n F k) (pooled n F (k+1)) ≤ step k m := by
  rw [← sum_block hk,← avg_range F le_rfl hk,← avg_const n (step k m)]
  exact avg_mono fun σ => h.budget σ k hk

theorem pooled_paid (h : Named n m s T F) (hs : s ≤ n) (hk : k ≤ n) :
    T * step k m ≤ firstPaid s k (pooled n F k) (pooled n F (k+1)) := by
  rw [← sum_head,← avg_range F hs hk,← avg_const n (T*step k m)]
  exact avg_mono fun σ => h.kept σ k hk _ (head_survives hs)

theorem pooled_zero (h : Named n m s T F) (hm : m < n) :
    pooled n F (m+1) = 0 := by
  have hb := pooled_budget h hm.le
  rw [step,ite_eq_right (lt_irrefl m),total] at hb
  have hx : 0 ≤ (m : ℝ)*pooled n F m := by
    by_cases he : m = 0
    · simp [he]
    · exact mul_nonneg (by positivity) (pooled_nn h (Nat.pos_of_ne_zero he) hm.le)
  have hg : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; linarith) hg)
    (pooled_nn h (Nat.succ_pos _) hm)

theorem pooled_weak (h : Named n m s T F) (hs : s ≤ n) :
    Weak n s (m+1) 1 T (pooled n F) := by
  refine ⟨fun j hj hn => pooled_nn h (by omega) hn,?_,?_⟩
  · intro j hj hn
    have he := pooled_budget h hn
    rwa [step,ite_eq_left (show m < j from hj)] at he
  · intro j hj hn
    have he := pooled_paid h hs hn
    rwa [step,ite_eq_left (show m < j from hj),mul_one] at he

/-- The same optimum applies even to arbitrary named rules on binary profiles. -/
theorem named_iff (hm : m < n) (hs : s ≤ n) (ht : 0 ≤ T) :
    (∃ f, Named n m s T f) ↔ T ≤ optimum n m s := by
  constructor
  · rintro ⟨f,h⟩
    by_cases he : s = 0
    · subst s
      have hl := h.kept 1 (m+1) hm ∅ ⟨empty_subset _,card_empty⟩
      simpa [step,optimum] using hl
    have hs₀ := Nat.pos_of_ne_zero he
    have hp : (0:ℝ) < s := by exact_mod_cast hs₀
    let t := T/s
    have hst : s*t = T := mul_div_cancel₀ _ hp.ne'
    have ht' : 0 ≤ t := div_nonneg ht hp.le
    have hw := pooled_weak h hs
    rw [← hst] at hw
    have hb := sub_nonneg.mpr (hw.slack hm hs hs₀)
    have hw' : Weak n s (m+1) (n*t+(1-n*t)) (s*t) (pooled n f) := by
      rw [add_sub_cancel]; exact hw
    have hg := weak_rows (f := s+1) hs₀ hs hm (by omega) ht' hb hw'
    rw [pooled_zero h hm,sub_zero,max_eq_right ht'] at hg
    exact (div_le_iff₀' hp).mp ((baseline_iff (by omega) hs ht').mpr ⟨hb,hg⟩)
  · intro he
    obtain ⟨r,hr⟩ := (complete hm hs ht).mpr he
    exact named_of_secure hr

end Rebate
