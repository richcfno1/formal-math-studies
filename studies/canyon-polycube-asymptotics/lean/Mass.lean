import Area

open Finset
namespace Canyon

noncomputable def q : ℝ := 2/3
theorem qpos : 0 < q := by unfold q; norm_num
theorem qle : q ≤ 1 := by unfold q; norm_num
theorem decline {i j : ℕ} (h : i ≤ j) : q^j ≤ q^i :=
  pow_le_pow_of_le_one qpos.le qle h

theorem mass_bound {X : Type} {s t : Finset X} {f : X → ℕ}
    {n : ℕ} (h : s ⊆ t) (g : ∀ x ∈ s, f x ≤ n) :
    (s.card : ℝ) * q^n ≤ ∑ x ∈ t, q^(f x) := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun x hx => decline (g x hx))).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => pow_nonneg qpos.le _))

theorem family_bound {X Y : Type} [DecidableEq X] {s : Finset X} {t : Finset Y}
    (F : Y → Finset X) {n : ℕ} {c : ℝ} (h : s ⊆ t.biUnion F)
    (g : ∀ y ∈ t, ((F y).card : ℝ) * q^n ≤ c) :
    (s.card : ℝ) * q^n ≤ t.card*c := by
  have k : (s.card : ℝ) ≤ ↑(∑ y ∈ t, (F y).card) :=
    by exact_mod_cast (card_le_card h).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_right k (pow_nonneg qpos.le n)).trans
  rw [Nat.cast_sum,sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum g

theorem box_count (v m : ℕ) : (box v m).card = v^m := by
  induction m with
  | zero => simp [box]
  | succ m ih =>
    rw [box,card_image_of_injective _ cons_inj,card_product,ih,Nat.card_Icc,
      Nat.add_sub_cancel,pow_succ']

theorem box_mass (v m : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ box v m, q^((x.map f).sum)) = (∑ a ∈ Icc 1 v, q^(f a))^m := by
  induction m with
  | zero => simp [box]
  | succ m ih =>
    rw [box,sum_image cons_inj.injOn,sum_product]
    simp only [List.map_cons,List.sum_cons,pow_add,← mul_sum,ih,← sum_mul,pow_succ']

theorem geom (v : ℕ) : (∑ a ∈ Icc 1 v, q^a) + 2*q^v = 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_Icc_succ_top (by omega),pow_succ]
    unfold q at *
    linarith

theorem basic_mass (v m : ℕ) : (∑ x ∈ box v m, q^x.sum) ≤ 2^m := by
  have u := box_mass v m id
  simp only [List.map_id,id_eq] at u
  rw [u]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg qpos.le _)
    (by linarith [geom v,pow_nonneg qpos.le v]) _

theorem trim_mass (v m : ℕ) :
    (∑ x ∈ box v m, q^(trim x)) ≤ ((v:ℝ)*m+1) * 2^m := by
  have qt := qpos
  induction m with
  | zero => simp [box,trim,peak]
  | succ m ih =>
    rw [box,sum_image cons_inj.injOn,sum_product]
    calc
      _ ≤ ∑ a ∈ Icc 1 v, ∑ x ∈ box v m, (q^x.sum + q^a*q^(trim x)) := by
        apply sum_le_sum
        intro a _
        apply sum_le_sum
        intro x _
        rw [trim_step]; split
        · exact le_add_of_nonneg_right (by positivity)
        · rw [pow_add];exact le_add_of_nonneg_left (by positivity)
      _ = v * (∑ x ∈ box v m, q^x.sum) +
          (∑ a ∈ Icc 1 v, q^a) * (∑ x ∈ box v m, q^(trim x)) := by
        simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_const,Nat.card_Icc,
          Nat.add_sub_cancel,nsmul_eq_mul]
      _ ≤ v*2^m + 2*(((v:ℝ)*m+1)*2^m) := by
        have r : (∑ a ∈ Icc 1 v, q^a) ≤ 2 := by linarith [geom v,pow_nonneg qpos.le v]
        gcongr
        · exact basic_mass _ _
      _ ≤ _ := by push_cast; rw [pow_succ]; nlinarith [show (0:ℝ) ≤ v*2^m by positivity]

theorem suppress {i j : ℕ} (g : 3 ≤ i) (h : 3 ≤ j) :
    (2:ℝ)^i * 2^j * q^((i-1)*(j-1)) ≤ 16 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le g
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : 4+2*a+2*b ≤ (3+a-1)*(3+b-1) := by
    rw [show 3+a-1=2+a by omega,show 3+b-1=2+b by omega]; nlinarith
  apply (mul_le_mul_of_nonneg_left (decline e) (by positivity : 0 ≤ (2:ℝ)^(3+a)*2^(3+b))).trans
  have u : ∀ k : ℕ, (2*q^2)^k ≤ 1 := fun k =>
    pow_le_one₀ (by have := qpos; positivity) (by unfold q; norm_num)
  rw [show (2:ℝ)^(3+a)*2^(3+b)*q^(4+2*a+2*b) =
      64*q^4*((2*q^2)^a*(2*q^2)^b) by
        simp only [pow_add,mul_pow,pow_mul];ring]
  have p := (mul_le_of_le_one_left (by have := qpos; positivity : 0 ≤ (2*q^2)^b) (u a)).trans (u b)
  exact (mul_le_of_le_one_right (by positivity) p).trans (by unfold q; norm_num)

end Canyon
