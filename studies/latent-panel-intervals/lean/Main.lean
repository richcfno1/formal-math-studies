import Failure

/-! A four-test obstruction. With only three reported pairs a missing
covariance can force a unique prevalence even with vacuous mean bands. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

def link (i j a b : Fin 4) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

instance linkDec (i j a b : Fin 4) : Decidable (link i j a b) := by unfold link; infer_instance

def chain (a b c : ℝ) : Box (Fin 4) where
  a _ := 0
  b _ := 1
  lo i j := (if link i j 0 1 then {a} else ∅) ∪ (if link i j 2 3 then {b} else ∅)
  hi i j := if link i j 1 2 then {c} else ∅

theorem link_swap (i j a b : Fin 4) : link i j a b ↔ link j i a b := by
  simp only [link,and_comm,or_comm]

theorem link_off (i a b : Fin 4) (h : a ≠ b) : ¬ link i i a b := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact h rfl

variable {p a b c : ℝ}

theorem chain_regular (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Regular (chain a b c) := by
  refine ⟨fun _ => le_rfl,fun _ => le_rfl,fun _ => zero_le_one,fun _ => zero_lt_one,
    fun _ => zero_lt_one,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [chain,link_swap i j]
  · intro i j
    simp only [chain,link_swap i j]
  · intro i z
    simp [chain,link_off i 0 1 (by decide),link_off i 2 3 (by decide)]
  · intro i z
    simp [chain,link_off i 1 2 (by decide)]
  · intro i j z hz
    simp only [chain] at hz
    split_ifs at hz <;> simp at hz <;> first | subst z; assumption | rcases hz with rfl|rfl <;> assumption
  · intro i j z hz
    simp only [chain] at hz
    split_ifs at hz <;> simp at hz
    subst z; exact hc

theorem chain_cap (hp : Inside p) (i : Fin 4) :
    cap (chain a b c) p i = sigma p := by
  have hr : raw (chain a b c) p i = 1 := by
    apply le_antisymm (min_le_left _ _)
    apply (raw_iff (chain a b c) hp i 1).mpr
    simp [chain,hp.1.le,hp.2.le]
  rw [cap,hr,mul_one]

theorem chain_pairs (x : Fin 4 → ℝ) :
    Between (chain a b c) (products x) ↔
    a ≤ x 0 * x 1 ∧ b ≤ x 2 * x 3 ∧ x 1 * x 2 ≤ c := by
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨hl 0 1 _ (by simp [chain,link]),hl 2 3 _ (by simp [chain,link]),
      hu 1 2 _ (by simp [chain,link])⟩
  · rintro ⟨ha,hb,hc⟩
    constructor
    · intro i j z hz
      simp only [chain,mem_union] at hz
      rcases hz with h|h
      · split at h
        next he =>
          simp only [mem_singleton] at h
          subst z
          rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ha
          · exact ha.trans_eq (mul_comm _ _)
        · simp at h
      · split at h
        next he =>
          simp only [mem_singleton] at h
          subst z
          rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hb
          · exact hb.trans_eq (mul_comm _ _)
        · simp at h
    · intro i j z hz
      simp only [chain] at hz
      split at hz
      next he =>
        simp only [mem_singleton] at hz
        subst z
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hc
        · exact (mul_comm _ _).trans_le hc
      · simp at hz

theorem chain_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : Inside p) :
    Realizes (chain a b c) p ↔
    a ≤ p*(1-p) ∧ b ≤ p*(1-p) ∧ a*b ≤ p*(1-p)*c := by
  have hr := chain_regular ha hb hc
  have hs := sigma_pos hp
  rw [← sigma_sq hp]
  constructor
  · rintro ⟨_,q,hq⟩
    let x := loading p q
    obtain ⟨h0,hx,hp'⟩ := (loading_iff hr hp (x := x)).mp ⟨q,hq,rfl⟩
    simp only [chain_cap hp] at hx
    obtain ⟨h₁,h₂,h₃⟩ := (chain_pairs x).mp hp'
    have mono (i j : Fin 4) : x i * x j ≤ sigma p * sigma p :=
      mul_le_mul (hx i) (hx j) (h0 j).le hs.le
    refine ⟨h₁.trans (mono 0 1),h₂.trans (mono 2 3),?_⟩
    calc
      a*b ≤ (x 0*x 1)*(x 2*x 3) := mul_le_mul h₁ h₂ hb.le (ha.le.trans h₁)
      _ = (x 0*x 3)*(x 1*x 2) := by ring
      _ ≤ _ := mul_le_mul (mono 0 3) h₃ (mul_pos (h0 _) (h0 _)).le (mul_pos hs hs).le
  · rintro ⟨h₁,h₂,h₃⟩
    let x (i : Fin 4) := if i = 1 then a/sigma p else if i = 2 then b/sigma p else sigma p
    have h0 (i : Fin 4) : 0 < x i := by
      unfold x; split_ifs <;> first | exact div_pos ha hs | exact div_pos hb hs | exact hs
    have hx (i : Fin 4) : x i ≤ cap (chain a b c) p i := by
      rw [chain_cap hp]
      unfold x; split_ifs
      · exact (div_le_iff₀ hs).mpr h₁
      · exact (div_le_iff₀ hs).mpr h₂
      · exact le_rfl
    have he : Between (chain a b c) (products x) := by
      rw [chain_pairs]
      norm_num [x,Fin.reduceEq,mul_div_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne']
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hs hs),mul_comm c]
      exact h₃
    obtain ⟨q,hq,_⟩ := (loading_iff hr hp).mpr ⟨h0,hx,he⟩
    exact ⟨hp,q,hq⟩

/-- The two outer bands alone permit a neighborhood of one half. Together
with the middle band they can force point identification. -/
theorem chain_pin {t : ℝ} (ht : 0 < t) (hu : t < 1/4) :
    Realizes (chain t t (4*t*t)) p ↔ p = 1/2 := by
  have hc : 0 < 4*t*t := by positivity
  constructor
  · intro h
    have hb := ((chain_iff ht ht hc h.1).mp h).2.2
    have hv : 1 ≤ 4*(p*(1-p)) := by
      apply (mul_le_mul_iff_left₀ (mul_pos ht ht)).mp
      linarith
    nlinarith [sq_nonneg (p-1/2)]
  · rintro rfl
    exact (chain_iff ht ht hc (by constructor <;> norm_num)).mpr
      ⟨by linarith,by linarith,by linarith⟩

end Panel
