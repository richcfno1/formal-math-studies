import Chains
open MeasureTheory Set
namespace Peak
noncomputable section

def I (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x
abbrev U := Set.Icc (0:ℝ) 1
abbrev V := Set.Ioo (0:ℝ) 1

theorem V.U {x : ℝ} (h : x ∈ V) : x ∈ Peak.U := ⟨h.1.le,h.2.le⟩

theorem I_le {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ V, f x ≤ g x) : I f ≤ I g :=
  intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) h

theorem I_sub {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    I (fun x => f x - g x) = I f - I g :=
  intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)

theorem I_add {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    I (fun x => f x + g x) = I f + I g :=
  intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)

theorem I_mul (c : ℝ) (f : ℝ → ℝ) : I (fun x => c * f x) = c * I f :=
  intervalIntegral.integral_const_mul c f

theorem I_rmul (c : ℝ) (f : ℝ → ℝ) : I (fun x => f x * c) = I f * c :=
  intervalIntegral.integral_mul_const c f

theorem I_eq {f g : ℝ → ℝ} (h : ∀ x ∈ U, f x = g x) : I f = I g := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun x hx => h x hx

def Up (F G : ℝ → ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≤ y → F x * G y ≤ F y * G x

theorem upOf {F G : ℝ → ℝ} (h : MonotoneOn (fun x => F x / G x) V)
    (p : ∀ x ∈ V, 0 < G x) : Up F G :=
  fun x hx y hy le => (div_le_div_iff₀ (p x hx) (p y hy)).mp (h hx hy le)

theorem downOf {F G : ℝ → ℝ} (h : AntitoneOn (fun x => F x / G x) V)
    (p : ∀ x ∈ V, 0 < G x) : Up G F := by
  intro x hx y hy le
  rw [mul_comm, mul_comm (G y)]
  exact (div_le_div_iff₀ (p y hy) (p x hx)).mp (h hx hy le)

theorem cross {F G h : ℝ → ℝ} (cF : Continuous F) (cG : Continuous G)
    (ch : Continuous h) (cmp : Up F G) {t : ℝ} (ht : t ∈ V)
    (lo : ∀ x ∈ V, x≤t → h x ≤ 0) (hi : ∀ x ∈ V, t≤x → 0 ≤ h x) :
    F t * I (fun x => h x * G x) ≤ G t * I (fun x => h x * F x) := by
  rw [← I_mul,← I_mul]
  apply I_le (continuous_const.mul (ch.mul cG)) (continuous_const.mul (ch.mul cF))
  intro x hx
  simp only [Pi.mul_apply]
  rcases le_total t x with b|b
  · nlinarith only [mul_le_mul_of_nonneg_left (cmp _ ht _ hx b) (hi _ hx b)]
  · nlinarith only [mul_le_mul_of_nonpos_left (cmp _ hx _ ht b) (lo _ hx b)]

theorem meanLower {F G : ℝ → ℝ} (cF : Continuous F) (cG : Continuous G)
    (cmp : Up F G) {t : ℝ} (ht : t ∈ V) (pf : 0 ≤ F t) (pg : 0 < G t)
    (known : t*I G ≤ I (fun x => x * G x)) : t*I F ≤ I (fun x => x * F x) := by
  have p := cross cF cG (h:=fun x => x-t) (by fun_prop) cmp ht
    (fun _ _ b => sub_nonpos.mpr b) (fun _ _ b => sub_nonneg.mpr b)
  have lin (g : ℝ → ℝ) (cg : Continuous g) : I (fun x => (x-t)*g x) =
      I (fun x => x*g x)-t*I g := by
    simp_rw [sub_mul]
    rw [I_sub (by fun_prop) (by fun_prop), I_mul]
  rw [lin _ cG, lin _ cF] at p
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg pf (sub_nonneg.mpr known)).trans p) pg)
end
end Peak
