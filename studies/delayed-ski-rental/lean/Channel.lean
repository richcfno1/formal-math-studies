import Threshold
/-! An arbitrary purchase-day-dependent finite-seed report channel.
The adversary first sees silence; when a report arrives on day j it can
stop the season on day j itself. Integer days start at zero. -/

noncomputable section
namespace Ski
open Finset

variable {b h i : ℕ} {L M : ℕ → ℕ → ℝ} {r s : ℝ} {x y : ℕ → ℝ}

structure Channel (α : Type*) [Fintype α] where
  w : ℕ → α → ℝ
  lag : ℕ → α → ℕ
  pos : ∀ i a, 0 ≤ w i a
  norm : ∀ i, ∑ a, w i a = 1

variable {α : Type*} [Fintype α] (c : Channel α)

def report (i : ℕ) (a : α) := i + c.lag i a

def loss (h i : ℕ) := ∑ a, c.w i a * ((h:ℝ) - min h (report c i a))

theorem report_ge (i : ℕ) (a : α) : i ≤ report c i a := Nat.le_add_right _ _

theorem loss_zero (hh : h ≤ i) : loss c h i = 0 := by
  unfold loss
  apply sum_eq_zero
  intro a _
  rw [min_eq_left (hh.trans (report_ge c i a)), sub_self, mul_zero]

theorem channel_law (b : ℕ) : Law b (loss c) := by
  refine ⟨fun i _ => loss_zero c le_rfl, fun h _ i _ => ?_, fun i k h _ hkh _ => ?_⟩
  · exact sum_nonneg fun a _ => mul_nonneg (c.pos i a)
      (sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _)))
  · rw [loss, loss, ← sum_sub_distrib]
    calc
      _ ≤ ∑ a, c.w i a * ((h:ℝ) - k) := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (c.pos i a)
        have ht : (min k (report c i a) : ℕ) ≤ min h (report c i a) :=
          min_le_min_right _ hkh
        linarith only [(Nat.cast_le (α := ℝ)).mpr ht]
      _ = _ := by rw [← sum_mul, c.norm, one_mul]

def alg (b i t : ℕ) : ℝ :=
  if i ≤ t then (b:ℝ)+1+i else (t:ℝ)+1

def opt (b t : ℕ) : ℝ := (min t b : ℕ) + (1:ℝ)

/-- Every stopping decision while waiting for the report agrees with
the silent path. The adversary is unconstrained after disclosure. -/
def Causal (h : ℕ) (f : ℕ → α → ℕ) : Prop :=
  ∀ i a k, k < report c i a → (f i a ≤ k ↔ h ≤ k)

def attack (h i : ℕ) (a : α) := min h (report c i a)

theorem attack_causal (h : ℕ) : Causal c h (attack c h) := by
  intro i a k hk
  unfold attack
  omega

theorem stopped_silent {f : ℕ → α → ℕ} (hf : Causal c h f) {a : α}
    (ha : h < report c i a) : f i a = h := by
  have ht := (hf i a h ha).mpr le_rfl
  exact le_antisymm ht ((hf i a _ (ht.trans_lt ha)).mp le_rfl)

theorem attack_le {f : ℕ → α → ℕ} (hf : Causal c h f) (i : ℕ) (a : α) :
    attack c h i a ≤ f i a := by
  by_cases ht : f i a < report c i a
  · exact (min_le_left _ _).trans ((hf i a _ ht).mp le_rfl)
  · exact (min_le_right _ _).trans (le_of_not_gt ht)

theorem bought (hi : i ≤ h) (a : α) : i ≤ attack c h i a := le_min hi (report_ge c _ _)

def deficit (b : ℕ) (r : ℝ) (i : ℕ) (f : ℕ → α → ℕ) :=
  ∑ a, c.w i a * (alg b i (f i a) - r * opt b (f i a))

def base (b : ℕ) (r : ℝ) (h : ℕ) := (h:ℝ) + 1 - r * opt b h

theorem attack_worst {f : ℕ → α → ℕ} (hf : Causal c h f) (b i : ℕ) (hr : 0 ≤ r) :
    deficit c b r i f ≤ deficit c b r i (attack c h) := by
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (c.pos i a)
  by_cases hi : i ≤ h
  · have hf' := attack_le c hf i a
    have ht := bought c hi a
    rw [alg, ite_eq_left (ht.trans hf'), alg, ite_eq_left ht]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr (min_le_min_right b hf')) 1) hr) _
  · have hl := lt_of_not_ge hi |>.trans_le (report_ge c i a)
    rw [stopped_silent c hf hl, attack, min_eq_left hl.le]

theorem silent_deficit {f : ℕ → α → ℕ} (hf : Causal c h f)
    (b : ℕ) (r : ℝ) (hi : h < i) : deficit c b r i f = base b r h := by
  unfold deficit base
  calc
    _ = ∑ a, c.w i a * ((h:ℝ) + 1 - r * opt b h) := by
      refine sum_congr rfl fun a _ => ?_
      rw [stopped_silent c hf (hi.trans_le (report_ge c i a)), alg, ite_eq_right hi.not_ge]
    _ = _ := by rw [← sum_mul, c.norm, one_mul]

theorem attack_deficit (b : ℕ) (r : ℝ) (hi : i ≤ h) :
    deficit c b r i (attack c h) = base b r h +
      ((b:ℝ) + i - h + r * loss c (min h b) i) := by
  rw [deficit, loss, mul_sum]
  let d := base b r h + ((b:ℝ)+i-h)
  calc
    _ = ∑ a, (c.w i a * d + r * (c.w i a * (((min h b : ℕ):ℝ) -
        min (min h b) (report c i a)))) := by
      refine sum_congr rfl fun a _ => ?_
      rw [alg, ite_eq_left (bought c hi a)]
      unfold d base opt attack
      rw [show min (min h (report c i a)) b = min (min h b) (report c i a) by omega]
      ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, c.norm, one_mul]; unfold d; ring

end Ski
