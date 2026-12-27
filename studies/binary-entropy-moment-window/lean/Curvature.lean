import Entropy

/-! Movement between third-moment slices has an explicit quadratic cost. -/
open Set Finset
noncomputable section
namespace Moment

def blend (t x y : ℝ) := (1-t)*x+t*y

def mix (t : ℝ) (M N : Law) : Law where
  I := M.I ⊕ N.I
  finite := inferInstance
  w := Sum.elim (fun i => (1-t)*M.w i) (fun i => t*N.w i)
  x := Sum.elim M.x N.x

theorem mix_value (t : ℝ) (M N : Law) (f : ℝ → ℝ) :
    avg (mix t M N) f = blend t (avg M f) (avg N f) := by
  unfold avg blend
  change (∑ i : M.I ⊕ N.I, (mix t M N).w i * f ((mix t M N).x i)) = _
  rw [Fintype.sum_sum_type,mul_sum,mul_sum]
  simp only [mix,Sum.elim_inl,Sum.elim_inr,mul_assoc]

variable {W : Window} {z y t κ : ℝ} {M N : Law} {f : ℝ → ℝ}

theorem mix_slice (h : Slice W z M) (k : Slice W y N) (ht : t ∈ Icc (0:ℝ) 1) :
    Slice W (blend t z y) (mix t M N) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    change M.I ⊕ N.I at i
    cases i with
    | inl i => exact mul_nonneg (sub_nonneg.mpr ht.2) (h.nn i)
    | inr i => exact mul_nonneg ht.1 (k.nn i)
  · intro i
    change M.I ⊕ N.I at i
    cases i with
    | inl i => exact h.loc i
    | inr i => exact k.loc i
  · have e := mix_value t M N (fun _ => 1)
    simpa [avg,h.mass,k.mass,blend] using e
  · rw [mix_value,h.one,k.one]
    unfold blend
    ring
  · rw [mix_value,h.two,k.two]
    unfold blend
    ring
  · rw [mix_value,h.three,k.three]
    unfold blend
    ring

theorem distance_high (h : Slice W z M) (y : ℝ) :
    avg M (square W y) = avg M (square W z) + W.v*(z-y)^2 := by
  let P := fun x => square W y x - square W z x
  have he := cubic_eval (f := P) h 0 (2*W.v*(y-z)) (y^2-z^2) (2*(z-y))
    (by intro x;unfold P square;ring)
  rw [show square W y = fun x => square W z x + P x by funext;unfold P;ring,
    avg_add,he]
  ring

theorem distance_low (h : Slice W z M) (y : ℝ) :
    avg M (pinned W y) = avg M (pinned W z) + (W.v^2/slack W)*(z-y)^2 := by
  let P := fun x => pinned W y x - pinned W z x
  let t := mid W z
  let u := mid W y
  have he := cubic_eval (f := P) h (W.a*W.b*(u^2-t^2))
    ((W.b-W.a)*(u^2-t^2)+2*W.a*W.b*(t-u))
    (2*(t-u)*(W.b-W.a)-(u^2-t^2)) (2*(u-t))
    (by intro x;unfold P pinned u t;ring)
  rw [show pinned W y = fun x => pinned W z x + P x by funext;unfold P;ring,
    avg_add,he]
  have eq : t*slack W = (W.b-W.a-z)*W.v := mid_eq W z
  have eq' : (u-t)*slack W = W.v*(z-y) := by
    unfold t u
    rw [sub_mul,mid_eq,mid_eq]
    ring
  have hh : W.v^2/slack W*(z-y)^2 = slack W*(u-t)^2 := by
    rw [div_mul_eq_mul_div,← mul_pow,← eq',div_eq_iff (slack_pos W).ne']
    ring
  rw [hh]
  unfold slack at eq ⊢
  linear_combination 2*(u-t)*eq

theorem gauss_vanish (W : Window) (z : ℝ) : avg (gauss W z) (square W z) = 0 := by
  rw [gauss_value]
  simp only [square,← product_rule,sub_self,zero_mul,mul_zero,ne_eq,zero_pow,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_div]

theorem lobatto_vanish (W : Window) (z : ℝ) : avg (lobatto W z) (pinned W z) = 0 := by
  rw [lobatto_value]
  simp [pinned]

def Bowl (W : Window) (g : ℝ → ℝ) (c : ℝ) :=
  ∀ x ∈ band W, ∀ y ∈ band W, ∀ t ∈ Icc (0:ℝ) 1,
    g (blend t x y) + c*t*(1-t)*(x-y)^2 ≤ blend t (g x) (g y)

theorem upper_shape (hf : Control W f κ) :
    Bowl W (fun z => - high W f z) (κ*W.v) := by
  intro x hx y hy t ht
  have hu := hf.up (mix_slice (gauss_slice hx) (gauss_slice hy) ht)
  rw [mix_value,mix_value,distance_high (gauss_slice hx),distance_high (gauss_slice hy),
    gauss_vanish,gauss_vanish] at hu
  unfold high blend at *
  linarith only [hu]

theorem lower_shape (hf : Control W f κ) :
    Bowl W (low W f) (κ*(W.v^2/slack W)) := by
  intro x hx y hy t ht
  have hu := hf.down (mix_slice (lobatto_slice hx) (lobatto_slice hy) ht)
  rw [mix_value,mix_value,distance_low (lobatto_slice hx),distance_low (lobatto_slice hy),
    lobatto_vanish,lobatto_vanish] at hu
  unfold low blend at *
  linarith only [hu]

theorem blend_mem (hz : z ∈ band W) (hy : y ∈ band W) (ht : t ∈ Icc (0:ℝ) 1) :
    blend t z y ∈ band W := feasible_band
  (mix_slice (gauss_slice hz) (gauss_slice hy) ht)

theorem bowl_gap {g : ℝ → ℝ} {c : ℝ} (h : Bowl W g c)
    (hz : z ∈ band W) (hmin : ∀ x ∈ band W, g z ≤ g x) (hy : y ∈ band W) :
    g z + c*(z-y)^2 ≤ g y := by
  suffices ∀ t ∈ Ioo (0:ℝ) 1, g z+c*t*(z-y)^2 ≤ g y by
    simpa using extend_le (f := fun t => g z+c*t*(z-y)^2)
      (g := fun _ => g y) (by fun_prop) continuous_const this
  intro t ht
  have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have he := h z hz y hy _ ht'
  have hm := hmin _ (blend_mem hz hy ht')
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht.2)
  unfold blend at he hm
  linarith only [he,hm]
end Moment
