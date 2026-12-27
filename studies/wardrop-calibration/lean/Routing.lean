import Envelope

/-!
# Resource model

A resource has actual latency a*x^k and perceived latency q*a*x^k.
The feasible set can encode equal loads across several resources,
so sums of powers on one physical link are included.
-/

open Finset
noncomputable section
namespace Wardrop
variable {I : Type*} {d : I → ℕ} {θ : I → ℝ} {β p : ℝ}
variable {E : Type*} [Fintype E] {k : E → ℕ} {q a x y : E → ℝ} {F : Set (E → ℝ)}

def Allowed (d : I → ℕ) (θ : I → ℝ) (k : ℕ) (q : ℝ) : Prop :=
  ∃ i j, d i = k ∧ d j = k ∧ θ i ≤ q ∧ q ≤ θ j

def Admitted (d : I → ℕ) (θ : I → ℝ) (k : E → ℕ) (q a : E → ℝ) : Prop :=
  ∀ e, Allowed d θ (k e) (q e) ∧ 0 ≤ a e

def cost (k : E → ℕ) (a x : E → ℝ) := ∑ e, a e * (x e)^(k e + 1)

def feedback (k : ℕ) (q a x : ℝ) := q*a*x^k

def vi (k : E → ℕ) (q a x y : E → ℝ) :=
  ∑ e, feedback (k e) (q e) (a e) (x e) * (y e - x e)

def Equilibrium (F : Set (E → ℝ)) (k : E → ℕ) (q a x : E → ℝ) : Prop :=
  x ∈ F ∧ ∀ y ∈ F, 0 ≤ vi k q a x y

def Safe (d : I → ℕ) (θ : I → ℝ) (β : ℝ) : Prop :=
  ∀ {E : Type} [Fintype E] (k : E → ℕ) (q a : E → ℝ) (F : Set (E → ℝ)),
    Admitted d θ k q a → (∀ z ∈ F, ∀ e, 0 ≤ z e) → ∀ x, Equilibrium F k q a x →
      ∀ y ∈ F, β * cost k a x ≤ cost k a y

theorem allowed_self (d : I → ℕ) (θ : I → ℝ) (i : I) :
    Allowed d θ (d i) (θ i) := ⟨i,i,rfl,rfl,le_rfl,le_rfl⟩

theorem allowed_pos (hc : Catalog d θ) {m : ℕ} {t : ℝ} (ht : Allowed d θ m t) : 0 < t := by
  obtain ⟨i,_,_,_,h,_⟩ := ht
  exact (hc.1 i).trans_le h

theorem allowed_cap (hc : Catalog d θ) {t : ℝ} (ht : Allowed d θ 0 t) : t ≤ 1 := by
  obtain ⟨_,j,_,h,_,ht'⟩ := ht
  exact ht'.trans (hc.2.1 j h)

theorem interval_line (hc : Catalog d θ) (hs : Supports d θ p β) {m : ℕ} {t z : ℝ}
    (ht : Allowed d θ m t) (hz : 0 ≤ z) : β ≤ line m (p*t) z := by
  obtain ⟨i,j,hi,hj,hlo,hhi⟩ := ht
  rcases le_total z 1 with hl|hl
  · have h := support_line hc hs i hz
    rw [hi] at h
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlo hs.1.le) (sub_nonneg.mpr hl)) _)
  have h := support_line hc hs j hz
  rw [hj] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonpos_right
    (mul_le_mul_of_nonneg_left hhi hs.1.le) (sub_nonpos.mpr hl)) _)

def tollGap (m : ℕ) (t a x y p β : ℝ) :=
  a*y^(m+1) - β*a*x^(m+1) - p*(feedback m t a x * (y-x))

theorem gap_scale (m : ℕ) (t a x z p β : ℝ) :
    tollGap m t a x (x*z) p β = a*x^(m+1)*(line m (p*t) z - β) := by
  unfold tollGap feedback line
  rw [mul_pow]
  ring

theorem gap_nonneg (hc : Catalog d θ) (hs : Supports d θ p β) {m : ℕ} {t A X Y : ℝ}
    (ht : Allowed d θ m t) (ha : 0 ≤ A) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ tollGap m t A X Y p β := by
  rcases hx.eq_or_lt with hx|hx
  · subst X
    by_cases hm : m = 0
    · subst m
      have hp : p*t ≤ 1 := (mul_le_of_le_one_left (allowed_pos hc ht).le hs.2.1).trans
        (allowed_cap hc ht)
      simp [tollGap,feedback]
      linarith only [mul_nonneg (mul_nonneg ha hy) (sub_nonneg.mpr hp)]
    simpa [tollGap,feedback,hm] using mul_nonneg ha (pow_nonneg hy (m+1))
  have hg := gap_scale m t A X (Y/X) p β
  rw [mul_div_cancel₀ _ hx.ne'] at hg
  rw [hg]
  exact mul_nonneg (mul_nonneg ha (pow_nonneg hx.le _))
    (sub_nonneg.mpr (interval_line hc hs ht (div_nonneg hy hx.le)))

theorem gap_sum (k : E → ℕ) (q a x y : E → ℝ) (p β : ℝ) :
    ∑ e, tollGap (k e) (q e) (a e) (x e) (y e) p β =
    cost k a y - β*cost k a x - p*vi k q a x y := by
  simp only [tollGap,cost,vi,mul_sum,sum_sub_distrib,mul_assoc]

theorem support_safe (hc : Catalog d θ) (hs : Supports d θ p β) : Safe d θ β := by
  intro E _ k q a F had hf x hx y hy
  have h := sum_nonneg (s := univ) (fun e _ => gap_nonneg hc hs
    (had e).1 (had e).2 (hf x hx.1 e) (hf y hy e))
  rw [gap_sum] at h
  linarith only [h,mul_nonneg hs.1.le (hx.2 y hy)]

end Wardrop
