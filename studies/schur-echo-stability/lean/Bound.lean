import Majorant

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

def cost (R w : ℕ → ℝ) (n : ℕ) :=
  form w (P R (n+1)) (Q R n) (n+1) n / D R n

def Admissible (R m : ℕ → ℝ) (n : ℕ) :=
  m 0 = 1 ∧ Positive m n ∧ Box R (solve m n) n

def Noise (w m v : ℕ → ℝ) (n : ℕ) (ε : ℝ) :=
  ∀ i ≤ n, |v i - m i| ≤ ε * w i

def Weights (w : ℕ → ℝ) := w 0 = 0 ∧ ∀ i, 0 ≤ w i

theorem prefix_box (h : Box R a n) (hk : k ≤ n) : Box R a k :=
  fun j hj => h j (by omega)

theorem prefix_caps (h : Caps R n) (hk : k ≤ n) : Caps R k :=
  fun j hj => h j (by omega)

theorem admitted (hr : Caps R n) (ha : Fit m a n) (hb : Box R a n) :
    Admissible R m n := by
  have hn := inside hr hb
  refine ⟨ha.1,positive_of_fit ha hn, fun j hj => ?_⟩
  rw [inverse_prefix ha hn j hj]
  exact hb j hj

theorem cost_nonneg (hr : Caps R (n+1)) (hw : Weights w) : 0 ≤ cost R w n := by
  have hc := prefix_caps hr (Nat.le_succ n)
  exact div_nonneg (form_nonneg hw.2
    (fun i => (coeff_nonneg (fun j hj => (hr j hj).1.le) i).1)
    (fun i => (coeff_nonneg (fun j hj => (hc j hj).1.le) i).2) _ _) (cap_pos hc).le

theorem chord_bound (hr : Caps R (n+1)) (ha : Fit m a (n+1)) (hb : Fit v b (n+1))
    (ga : Box R a (n+1)) (gb : Box R b (n+1)) (hw : Noise w m v (n+1) ε) :
    |a n - b n| ≤ ε * cost R w n := by
  have hc := prefix_caps hr (Nat.le_succ n)
  have gd := prefix_box gb (Nat.le_succ n)
  have hd := dpos (inside hc gd)
  rw [cost,← mul_div_assoc,le_div_iff₀ (cap_pos hc)]
  apply (mul_le_mul_of_nonneg_left (D_bound hc gd) (abs_nonneg (a n - b n))).trans
  rw [← abs_of_pos hd,← abs_mul,contrast ha hb,← scale]
  exact majorize hw (fun i => (coeff_bound ga i).1) (fun i => (coeff_bound gd i).2)

theorem simultaneous_bound (hr : Caps R n) (hm : Admissible R m n)
    (hv : Admissible R v n) (hw : Noise w m v n ε) :
    ∀ j < n, |solve m n j - solve v n j| ≤ ε * cost R w j := by
  intro j hj
  have hh : j+1 ≤ n := hj
  exact chord_bound (prefix_caps hr hh) (shorter (decode_positive hm.1 hm.2.1).1 hh)
    (shorter (decode_positive hv.1 hv.2.1).1 hh) (prefix_box hm.2.2 hh)
    (prefix_box hv.2.2 hh) (fun i hi => hw i (hi.trans hh))

end Echo
