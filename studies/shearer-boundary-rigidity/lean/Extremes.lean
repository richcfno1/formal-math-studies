import Degree
import Corridor
import Examples

/-!
# Extremal root distances at fixed order

The same finite maximum controls both a universal obstruction and explicit
witnesses. Using natural powers keeps the two sides comparable without
rounding a continuous optimum.
-/

open Finset
open scoped Classical
noncomputable section
namespace Shearer

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {b x : ℝ} {D n : ℕ}

def RealGap (n : ℕ) (g : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (a y : ℝ),
    Fintype.card W = n ∧ H.Connected ∧ First H a ∧ a < y ∧ I H y = 0 ∧ g = y - a

def envelope (n : ℕ) : ℝ :=
  (range (n+1)).sup' (by simp) (fun s => (s:ℝ)^(n-s))

theorem envelope_at {s : ℕ} (hs : s ≤ n) : (s:ℝ)^(n-s) ≤ envelope n :=
  le_sup' (fun j : ℕ => (j:ℝ)^(n-j)) (mem_range.mpr (Nat.lt_succ_of_le hs))

theorem envelope_pos (n : ℕ) : 1 ≤ envelope n := by
  simpa using envelope_at (le_refl n)

theorem plane_separation {z : ℂ} (hc : G.Connected) (hd : ∀ i j, G.dist i j ≤ D)
    (hb : First G b) (hz : I G z = 0) (hne : z ≠ b) :
    b^(D+3) ≤ 4 * (Fintype.card V : ℝ)^2 * ‖z-b‖^2 := by
  have he := reciprocal_separation hc hd hb hz hne
  have h := (mul_le_mul_of_nonneg_left (hb.2.2 _ hz hne).le (Real.sqrt_nonneg _)).trans he
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hb.1.le) h 2
  rw [mul_pow, Real.sq_sqrt (pow_nonneg hb.1.le _), ← pow_add] at hs
  exact hs.trans (le_of_eq (by ring))

theorem real_separation (hc : G.Connected) (hd : ∀ i j, G.dist i j ≤ D)
    (hb : First G b) (hx : I G x = 0) (hbx : b < x) :
    b^(D+3) ≤ 4 * (Fintype.card V : ℝ)^2 * (x-b)^2 := by
  have he := plane_separation hc hd hb hx (mt Complex.ofReal_inj.mp hbx.ne')
  rwa [← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hbx.le)] at he

theorem real_order (hc : G.Connected) (hb : First G b) (hx : I G x = 0) (hbx : b < x) :
    1 ≤ 4 * (Fintype.card V : ℝ)^(Fintype.card V + 4) * (x-b)^2 := by
  have hn := Fintype.card_pos_iff.mpr hc.nonempty
  have h := real_separation hc (order_distance hc) hb hx hbx
  rw [show Fintype.card V - 1 + 3 = Fintype.card V + 2 by omega] at h
  have h₁ := one_le_pow₀ (first_size hc hb) (n := Fintype.card V + 2)
  rw [mul_pow] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [show Fintype.card V + 4 = Fintype.card V + 2 + 2 from rfl,
    pow_add _ (Fintype.card V + 2)]
  exact le_of_eq (by ring)

theorem width_cost (hc : G.Connected) (hb : First G b) (i j : V) :
    1 ≤ (12 * ((Fintype.card V - G.dist i j : ℕ) : ℝ)) * b := by
  let s := Fintype.card V - G.dist i j
  have hn := Fintype.card_pos_iff.mpr hc.nonempty
  have hD := order_distance hc i j
  have hs : 1 ≤ s := by unfold s; omega
  have hdeg (u : V) : (univ.filter (fun v => G.Adj u v)).card ≤ s + 1 := by
    have he := closed_corridor hc i j u
    unfold s
    omega
  have h := degree_first hc hb hdeg
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hb.1.le)
  change 4 * (↑(s+1) + 1 : ℝ) ≤ 12 * (s:ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  linarith

theorem charge_width {n D : ℕ} (hd : D ≤ n) :
    (12 * ((n-D : ℕ) : ℝ))^(D+3) ≤ 12^n * envelope n * (12*(n:ℝ))^3 := by
  have h := envelope_at (Nat.sub_le n D)
  rw [Nat.sub_sub_self hd] at h
  rw [pow_add, mul_pow _ _ D]
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 12) hd) h
      (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n D)) (by norm_num)) _)
    (by positivity) (mul_nonneg (by positivity) (zero_le_one.trans (envelope_pos _)))

theorem plane_envelope {z : ℂ} (hc : G.Connected) (hb : First G b)
    (hz : I G z = 0) (hne : z ≠ b) :
    let m := Fintype.card V
    1 ≤ 4 * (m:ℝ)^2 * (12*(m:ℝ))^3 * 12^m * envelope m * ‖z-b‖^2 := by
  obtain ⟨i,j,hd⟩ := longest hc
  have he := plane_separation hc hd hb hz hne
  have hcost := one_le_pow₀ (width_cost hc hb i j) (n := G.dist i j + 3)
  rw [mul_pow] at hcost
  have h₁ := hcost.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₂ := charge_width ((order_distance hc i j).trans (Nat.sub_le _ _))
  exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq (by ring)))

theorem envelope_lower {g : ℝ} (hg : RealGap n g) :
    1 ≤ 4 * (n:ℝ)^2 * (12*(n:ℝ))^3 * 12^n * envelope n * g^2 := by
  obtain ⟨W,inst,H,a,y,rfl,hc,hb,hxy,hx,rfl⟩ := hg
  have he := plane_envelope hc hb hx (mt Complex.ofReal_inj.mp hxy.ne')
  rwa [← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hxy.le)] at he

theorem bar_gap {L k j : ℕ} (hl : 10 ≤ L) (hk : 3 ≤ k) (hj : j ≤ 1) :
    ∃ g, RealGap (2*L+2*k+1+j) g ∧ 0 < g ∧ g ≤ 4 * (1/(L:ℝ))^(k-1) := by
  obtain ⟨b,x,hb,hbx,hx,hg⟩ := bar_roots hl hk hj
  exact ⟨x-b,⟨_,inferInstance,bar L k j,b,x,bar_size _ _ _,bar_connected _ _ _,
    hb,hbx,hx,rfl⟩,sub_pos.mpr hbx,hg⟩

theorem fit_parameters {s : ℕ} (hn : 32 ≤ n) (hs : s ≤ n) :
    ∃ L k j : ℕ, 10 ≤ L ∧ 3 ≤ k ∧ j ≤ 1 ∧ 2*L+2*k+1+j = n ∧
      s ≤ 3*L ∧ (n-s ≤ (k-1)*2 ∨ (L = 10 ∧ n-s ≤ (k-1)*2 + 24)) := by
  let L := max 10 (s / 2 - 4)
  refine ⟨L,(n-1)/2-L,(n-1)%2,?_⟩
  unfold L
  omega

theorem fit_cost {s L k : ℕ} (hl : 10 ≤ L) (hs : s ≤ 3*L)
    (he : n-s ≤ (k-1)*2 ∨ (L = 10 ∧ n-s ≤ (k-1)*2 + 24)) :
    (s:ℝ)^(n-s) ≤ 3^n * (L:ℝ)^((k-1)*2) * 10^24 := by
  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have h : (L:ℝ)^(n-s) ≤ (L:ℝ)^((k-1)*2) * 10^24 := by
    rcases he with he | ⟨rfl,he⟩
    · exact (pow_le_pow_right₀ hl' he).trans (le_mul_of_one_le_right
        (by positivity) (one_le_pow₀ (by norm_num)))
    · have h' := pow_le_pow_right₀ hl' he
      rw [pow_add,Nat.cast_ofNat] at h'
      exact h'
  rw [mul_assoc]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg s) (show (s:ℝ) ≤ 3*L by exact_mod_cast hs)
    (n-s)).trans ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) h
    (by positivity) (by positivity)

theorem envelope_upper (hn : 32 ≤ n) :
    ∃ g, RealGap n g ∧ envelope n * g^2 ≤ 16 * 3^n * 10^24 := by
  obtain ⟨s,hs,he⟩ := exists_mem_eq_sup' (show (range (n+1)).Nonempty by simp)
    (fun j : ℕ => (j:ℝ)^(n-j))
  obtain ⟨L,k,j,hl,hk,hj,hn',hs',he'⟩ := fit_parameters hn (Nat.le_of_lt_succ (mem_range.mp hs))
  obtain ⟨g,hg,hpos,hmax⟩ := bar_gap hl hk hj
  rw [hn'] at hg
  refine ⟨g,hg,?_⟩
  have hc : envelope n ≤ 3^n * (L:ℝ)^((k-1)*2) * 10^24 :=
    he.le.trans (fit_cost hl hs' he')
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  refine (mul_le_mul hc (pow_le_pow_left₀ hpos.le hmax 2)
    (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul, one_div, inv_pow]
  exact le_of_eq (by field_simp; ring)

end Shearer
