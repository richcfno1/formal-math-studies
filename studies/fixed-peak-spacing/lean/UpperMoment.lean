import Ordering

namespace Peak
noncomputable section

def envelope (x : ℝ) := 1+x+(1-x)^3/3

def upperM (a : ℕ) : ℝ := 2-35/(36*(2*(a:ℝ)+1))

theorem envelope_cont : Continuous envelope := by unfold envelope; fun_prop

theorem envelope_mono : MonotoneOn envelope U := by
  intro x hx y hy le
  obtain ⟨u,v⟩ := hx
  obtain ⟨p,q⟩ := hy
  have h : 0 ≤ 3*x+3*y-x^2-x*y-y^2 := by
    nlinarith [mul_le_mul_of_nonneg_left v u,mul_le_mul_of_nonneg_left q p,
      mul_le_mul_of_nonneg_left q u]
  unfold envelope
  linarith [mul_nonneg (sub_nonneg.mpr le) h]

theorem upperM_crossing {a : ℕ} (ha : 3 ≤ a) :
    ∃ t ∈ V, envelope t = upperM a := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  apply intermediate_value_Ioo zero_le_one envelope_cont.continuousOn
  constructor
  · unfold envelope upperM
    norm_num
    field_simp
    linarith
  · unfold envelope upperM
    norm_num
    positivity

namespace Upper

theorem monomial (k : ℕ) : I (fun x => x^k) = 1/((k:ℝ)+1) := by
  unfold I
  rw [integral_pow]
  simp

theorem expansion (k : ℕ) : I (fun x => envelope x * x^k) =
    (4/3) * (1/((k:ℝ)+1)) + 1/((k:ℝ)+3) - (1/3) * (1/((k:ℝ)+4)) := by
  have e : (fun x : ℝ => envelope x * x^k) =
      fun x => 4/3*x^k + x^(k+2) - 1/3*x^(k+3) := by
    funext x
    unfold envelope
    rw [pow_add,pow_add]
    ring
  rw [e,I_sub (by fun_prop) (by fun_prop),I_add (by fun_prop) (by fun_prop),
    I_mul,I_mul,monomial,monomial,monomial]
  push_cast
  ring

theorem rational {p : ℝ} (hp : 6 ≤ p) :
    (4/3) * (1/p) + 1/(p+2) - (1/3) * (1/(p+3)) ≤
      (2-35/(36*(p+1))) * (1/p) := by
  have pos : 0 < p := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p+11 by positivity)]

theorem weighted {a : ℕ} (ha : 3 ≤ a) :
    I (fun x => envelope x * x^(2*a-1)) ≤ upperM a * I (fun x => x^(2*a-1)) := by
  rw [expansion,monomial,upperM]
  have eq : ((2*a-1 : ℕ) : ℝ)+1 = 2*(a:ℝ) := by exact_mod_cast (show 2*a-1+1=2*a by omega)
  rw [eq,show ((2*a-1 : ℕ) : ℝ)+3=2*(a:ℝ)+2 by linarith,
    show ((2*a-1 : ℕ) : ℝ)+4=2*(a:ℝ)+3 by linarith]
  exact rational (by exact_mod_cast (show 6 ≤ 2*a by omega))

end Upper

theorem upperMoment {a : ℕ} (ha : 3 ≤ a) {F : ℝ → ℝ} (cf : Continuous F)
    (hn : ∀ x ∈ U, 0 ≤ F x) (cmp : Up (fun x => x^(2*a-1)) F) :
    I (fun x => envelope x * F x) ≤ upperM a * I F := by
  obtain ⟨t,ht,eq⟩ := upperM_crossing ha
  have cp : Continuous (fun x : ℝ => x^(2*a-1)) := by fun_prop
  have p := cross cp cf (h := fun x => envelope x - upperM a)
    (envelope_cont.sub continuous_const) cmp ht
    (fun _ hx le => sub_nonpos.mpr ((envelope_mono (V.U hx) (V.U ht) le).trans_eq eq))
    (fun _ hx le => sub_nonneg.mpr (eq.symm.trans_le (envelope_mono (V.U ht) (V.U hx) le)))
  have lin (g : ℝ → ℝ) (cg : Continuous g) :
      I (fun x => (envelope x - upperM a)*g x) =
        I (fun x => envelope x * g x) - upperM a * I g := by
    simp_rw [sub_mul]
    rw [I_sub (f := fun x => envelope x * g x) (g := fun x => upperM a * g x)
      (envelope_cont.mul cg) (continuous_const.mul cg),I_mul]
  rw [lin _ cf,lin _ cp] at p
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (pow_pos ht.1 (2*a-1))
  exact p.trans (mul_nonpos_of_nonneg_of_nonpos (hn _ (V.U ht))
    (sub_nonpos.mpr (Upper.weighted ha)))

end
end Peak
