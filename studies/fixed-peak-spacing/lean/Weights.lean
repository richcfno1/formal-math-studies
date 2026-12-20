import Context
import KBounds
import UpperMoment
import LowerMoment
namespace Peak
noncomputable section

def tailWeight (L : List ℕ) (x : ℝ) := chain L x 1

theorem oneU : (1:ℝ) ∈ U := by simp [U]
theorem tailNN (L : List ℕ) {x : ℝ} (h : x ∈ U) : 0 ≤ tailWeight L x :=
  chain_nonneg L h.1 zero_le_one

theorem tailEval (c : ℕ) (L : List ℕ) (x : ℝ) :
    tailWeight (c::L) x = outer L (K c x) := by
  by_cases h : L=[]
  · subst L; simp [tailWeight,chain,outer_empty]
  rw [tailWeight,chain_cons c h,outer_full h,I]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp
  ring

theorem Up.mul {F G f g : Fn} (u : Up F G) (v : Up f g)
    (nnF : ∀ x ∈ V, 0 ≤ F x) (nnG : ∀ x ∈ V, 0 ≤ G x)
    (nnf : ∀ x ∈ V, 0 ≤ f x) (nng : ∀ x ∈ V, 0 ≤ g x) :
    Up (fun x => F x*f x) (fun x => G x*g x) := by
  intro x hx y hy h
  have z := mul_le_mul (u x hx y hy h) (v x hx y hy h)
    (mul_nonneg (nnf _ hx) (nng _ hy)) (mul_nonneg (nnF _ hy) (nnG _ hx))
  dsimp; nlinarith only [z]

theorem tailUp {c : ℕ} {G : Fn} (L : List ℕ)
    (u : ∀ y ∈ U, Up (fun x => K c x y) G) : Up (tailWeight (c::L)) G := by
  intro x hx z hz h
  rw [tailEval,tailEval,← outer_rmul,← outer_rmul]
  exact outer_mono L ((K_comp c continuous_const continuous_id).mul continuous_const)
    ((K_comp c continuous_const continuous_id).mul continuous_const) (fun y hy => u y hy _ hx _ hz h)

theorem tailDown {c : ℕ} {G : Fn} (L : List ℕ)
    (u : ∀ y ∈ U, Up G (fun x => K c x y)) : Up G (tailWeight (c::L)) := by
  intro x hx z hz h
  rw [tailEval,tailEval,← outer_mul,← outer_mul]
  exact outer_mono L (continuous_const.mul (K_comp c continuous_const continuous_id))
    (continuous_const.mul (K_comp c continuous_const continuous_id)) (fun y hy => u y hy _ hx _ hz h)

theorem tailMono (L : List ℕ) : MonotoneOn (tailWeight L) U := by
  intro x hx z hz e
  cases L with
  | nil => simp [tailWeight,chain]
  | cons d l =>
    rw [tailEval,tailEval]
    exact outer_mono l (K_comp d continuous_const continuous_id) (K_comp d continuous_const continuous_id)
      (fun y hy => K_mono d hy.1 hx.1 hz.1 e)

theorem incPower {a c : ℕ} (ha : 3 ≤ a) (hc : a ≤ c)
    {y : ℝ} (hy : y ∈ U) : Up (fun x => K c x y) (fun x => (1+x)^(a-1)) := by
  have u : Up (fun x => K c x y) (fun x => (1+x)^(c-1)) :=
    upOf ((K_inc_one (ha.trans hc) hy).mono (fun _ h => V.U h)) (fun x hx => by have := hx.1; positivity)
  intro x hx z hz h
  have hg : 0 < (1+x)^(c-a) := by have := hx.1; positivity
  apply le_of_mul_le_mul_left _ hg
  have l := pow_le_pow_left₀ (by linarith [hx.1] : 0 ≤ 1+x) (show 1+x ≤ 1+z by linarith) (c-a)
  have v := u x hx z hz h
  dsimp only at v ⊢
  rw [show c-1=(a-1)+(c-a) by omega,pow_add,pow_add] at v
  nlinarith only [v, mul_le_mul_of_nonneg_left l
    (mul_nonneg (K_nonneg c hx.1.le hy.1) (pow_nonneg (by linarith [hz.1] : 0 ≤ 1+z) (a-1)))]

theorem decPower {a c : ℕ} (hc : 3≤c) (he : c-2≤a)
    {y : ℝ} (hy : y ∈ U) : Up (fun x => x^a) (fun x => K c x y) := by
  have u : Up (fun x => x^(c-2)) (fun x => K c x y) :=
    downOf ((K_dec_pow hc hy.1).mono (fun _ hx => hx.1)) (fun x hx => by have := hx.1; positivity)
  intro x hx z hz h
  have l := pow_le_pow_left₀ hx.1.le h (a-(c-2))
  have v := mul_le_mul (u _ hx _ hz h) l (pow_nonneg hx.1.le _)
    (mul_nonneg (pow_nonneg hz.1.le _) (K_nonneg c hx.1.le hy.1))
  dsimp only
  rw [show a=(c-2)+(a-(c-2)) by omega, pow_add, pow_add]
  nlinarith only [v]

end
end Peak
