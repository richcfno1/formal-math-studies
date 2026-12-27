import Gauss

/-! The three-node rule through both extremes. -/
open Set
noncomputable section
namespace Moment
variable {W : Window} {z : ℝ}

def mid (W : Window) (z : ℝ) := (W.b-W.a-z)*W.v/slack W

theorem mid_eq (W : Window) (z : ℝ) :
    mid W z * slack W = (W.b-W.a-z)*W.v := div_mul_cancel₀ _ (slack_pos W).ne'

theorem mid_bounds (hz : z ∈ band W) :
    0 ≤ W.v + W.b*mid W z ∧ 0 ≤ W.v - W.a*mid W z := by
  have hl := hz.1
  have hr := hz.2
  unfold left at hl
  unfold right at hr
  rw [sub_le_iff_le_add,div_le_iff₀ W.pa] at hl
  rw [le_sub_comm,div_le_iff₀ W.pb] at hr
  have hv := W.pv
  have he := mid_eq W z
  unfold slack at he
  constructor <;> apply nonneg_of_mul_nonneg_left _ (slack_pos W) <;> unfold slack
  · linear_combination W.v*hr - W.b*he
  · linear_combination W.v*hl + W.a*he

theorem mid_in (hz : z ∈ band W) : mid W z ∈ Ioo (-W.a) W.b := by
  obtain ⟨hl,hr⟩ := mid_bounds hz
  constructor
  · apply lt_of_mul_lt_mul_left _ W.pb.le
    linarith [W.room]
  · apply lt_of_mul_lt_mul_left _ W.pa.le
    linarith [W.room]

theorem mid_left (W : Window) : mid W (left W) = W.v/W.a := by
  unfold mid left slack
  have hr := sub_pos.mpr W.room
  have hp := W.pa
  rw [div_eq_iff hr.ne']
  field_simp
  ring

theorem mid_right (W : Window) : mid W (right W) = -(W.v/W.b) := by
  unfold mid right slack
  have hr := sub_pos.mpr W.room
  have hp := W.pb
  rw [div_eq_iff hr.ne']
  field_simp
  ring

def triple (A B C x y z : ℝ) : Law :=
  ⟨Option Bool,inferInstance,
    fun k => match k with | none => A | some true => B | some false => C,
    fun k => match k with | none => x | some true => y | some false => z⟩

theorem mean_three (A B C x y z : ℝ) (f : ℝ → ℝ) :
    avg (triple A B C x y z) f = A*f x + B*f y + C*f z := by
  unfold avg
  change (∑ i : Option Bool, (triple A B C x y z).w i * f ((triple A B C x y z).x i)) = _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [triple,add_assoc]

def lobatto (W : Window) (z : ℝ) :=
  let t := mid W z
  triple ((W.v+W.b*t)/((W.a+t)*(W.a+W.b))) (slack W/((W.a+t)*(W.b-t)))
    ((W.v-W.a*t)/((W.a+W.b)*(W.b-t))) (-W.a) t W.b

theorem lobatto_value (W : Window) (z : ℝ) (f : ℝ → ℝ) :
    avg (lobatto W z) f =
      ((W.v+W.b*mid W z)/((W.a+mid W z)*(W.a+W.b)))*f (-W.a) +
      (slack W/((W.a+mid W z)*(W.b-mid W z)))*f (mid W z) +
      ((W.v-W.a*mid W z)/((W.a+W.b)*(W.b-mid W z)))*f W.b :=
  mean_three _ _ _ _ _ _ _

theorem lobatto_slice (hz : z ∈ band W) : Slice W z (lobatto W z) := by
  obtain ⟨hl,hr⟩ := mid_bounds hz
  obtain ⟨hp,hq⟩ := mid_in hz
  have h1 : 0 < W.a + mid W z := by linarith
  have h2 := sub_pos.mpr hq
  have h3 := add_pos W.pa W.pb
  have hs := slack_pos W
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    change Option Bool at i
    cases i with
    | none => exact div_nonneg hl (mul_pos h1 h3).le
    | some i =>
      cases i
      · exact div_nonneg hr (mul_pos h3 h2).le
      · exact (div_pos hs (mul_pos h1 h2)).le
  · intro i
    change Option Bool at i
    cases i with
    | none => exact ⟨le_rfl,hp.le.trans hq.le⟩
    | some i =>
      cases i
      · exact ⟨hp.le.trans hq.le,le_rfl⟩
      · exact ⟨hp.le,hq.le⟩
  · suffices avg (lobatto W z) (fun _ => 1) = 1 by simpa [avg] using this
    rw [lobatto_value]
    unfold slack
    field_simp
    ring
  · rw [lobatto_value]
    unfold slack
    field_simp
    ring
  · rw [lobatto_value]
    unfold slack
    field_simp
    ring
  · rw [lobatto_value]
    have hm := mid_eq W z
    unfold slack at hm ⊢
    field_simp
    linear_combination -(W.a+mid W z)*(W.a+W.b)*(W.b-mid W z)*hm
end Moment
