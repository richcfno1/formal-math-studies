import Energy

noncomputable section
namespace ConeCount
open Finset

variable {x y d : ℕ} {e f : Edge}

def box (x y : ℕ) : Finset Edge :=
  Ioc (x/16) x ×ˢ Ioc 0 y

def primitive (x y : ℕ) := (box x y).filter (fun e => Nat.Coprime e.1 e.2)

def multiples (x y d : ℕ) : Finset Edge :=
  ((Ioc 0 (x/d)) ×ˢ (Ioc 0 (y/d))).image (fun e : Edge => (d*e.1,d*e.2))

theorem box_card (x y : ℕ) : (box x y).card = (x-x/16)*y := by
  simp [box,card_product]

theorem mem_primitive :
    e ∈ primitive x y ↔ x/16 < e.1 ∧ e.1 ≤ x ∧ 0 < e.2 ∧ e.2 ≤ y ∧ Nat.Coprime e.1 e.2 := by
  simp only [primitive,box,mem_filter,mem_product,mem_Ioc]
  tauto

theorem primitive_unique (a : Valid e) (b : Valid f)
    (u : Nat.Coprime e.1 e.2) (v : Nat.Coprime f.1 f.2)
    (h : slope e = slope f) : e = f := by
  have pa : (0:ℚ) < e.1 := by exact_mod_cast a.1
  have pb : (0:ℚ) < f.1 := by exact_mod_cast b.1
  have t : e.2*f.1 = f.2*e.1 := by exact_mod_cast (div_eq_div_iff pa.ne' pb.ne').mp h
  have w : e.1 = f.1 := Nat.dvd_antisymm
    (u.dvd_of_dvd_mul_left (t ▸ dvd_mul_left _ _))
    (v.dvd_of_dvd_mul_left (t.symm ▸ dvd_mul_left _ _))
  rw [← w] at t
  exact Prod.ext w (mul_right_cancel₀ a.1.ne' t)

theorem reciprocal_sum (m : ℕ) (h : 0 < m) :
    ∑ j ∈ range m, (1:ℚ)/(j+2)^2 ≤ 3/4 - (1:ℚ)/((m:ℚ)+1) := by
  induction m,h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_range_succ]
    push_cast
    apply le_trans (add_le_add_left ih _)
    have u : 0 < (m:ℚ)+1 := by positivity
    rw [show (m:ℚ)+1+1=m+2 by ring]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℚ) m]

theorem mult_count (x y d : ℕ) (h : 0 < d) :
    ((multiples x y d).card : ℚ) ≤ x*y*((1:ℚ)/(d:ℚ)^2) := by
  have a : (multiples x y d).card ≤ x/d*(y/d) := by
    unfold multiples
    apply card_image_le.trans
    simp [card_product]
  have b : (multiples x y d).card*d^2 ≤ x*y := by
    apply (Nat.mul_le_mul_right _ a).trans
    rw [show x/d*(y/d)*d^2=x/d*d*(y/d*d) by ring]
    exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast b

theorem mult_total (x y : ℕ) (h : 0 < x) :
    4 * ((range x).biUnion (fun i => multiples x y (i+2))).card ≤ 3*(x*y) := by
  let M := (range x).biUnion (fun i => multiples x y (i+2))
  have a : (M.card:ℚ) ≤ (x:ℚ)*y*(3/4) := by
    calc
      _ ≤ ((∑ i ∈ range x, (multiples x y (i+2)).card : ℕ) : ℚ) := by
        exact_mod_cast (card_biUnion_le (s := range x) (t := fun i => multiples x y (i+2)))
      _ ≤ (x:ℚ)*y*∑ i ∈ range x, (1:ℚ)/(i+2)^2 := by
        rw [mul_sum,Nat.cast_sum]
        apply sum_le_sum
        intro i _
        simpa using mult_count x y (i+2) (by omega)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (reciprocal_sum _ h).trans (sub_le_self _ (by positivity))
  exact_mod_cast (show 4*(M.card:ℚ) ≤ 3*(x*y:ℚ) by linarith)

theorem quotient_mem {b : ℕ} (p : 0 < b) (u : b ≤ x) (h : d ∣ b) :
    b/d ∈ Ioc 0 (x/d) := by
  have t := Nat.mul_div_cancel' h
  refine mem_Ioc.mpr ⟨?_,Nat.div_le_div_right u⟩
  by_contra! w
  rw [show b/d=0 by exact Nat.eq_zero_of_le_zero w,mul_zero] at t
  omega

theorem primitive_size (x y : ℕ) (h : 0 < x) :
    x*y ≤ 8*(primitive x y).card ∧ (primitive x y).card ≤ x*y := by
  let M := (range x).biUnion (fun i => multiples x y (i+2))
  have b : box x y ⊆ primitive x y ∪ M := by
    intro e he
    apply mem_union.mpr
    by_cases a : Nat.Coprime e.1 e.2
    · exact Or.inl (mem_filter.mpr ⟨he,a⟩)
    right
    obtain ⟨l,r⟩ := mem_product.mp he
    obtain ⟨p,q⟩ := mem_Ioc.mp l
    obtain ⟨u,v⟩ := mem_Ioc.mp r
    have w : 0 < e.1 := by omega
    let d := Nat.gcd e.1 e.2
    have hi : d ≤ x := (Nat.gcd_le_left _ w).trans q
    have lo : 2 ≤ d := by
      have f : 0 < d := Nat.gcd_pos_of_pos_left _ w
      have g : d ≠ 1 := a
      omega
    have j := Nat.gcd_dvd_left e.1 e.2
    have k := Nat.gcd_dvd_right e.1 e.2
    apply mem_biUnion.mpr
    refine ⟨d-2,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel lo,multiples]
    exact mem_image.mpr ⟨(e.1/d,e.2/d),mem_product.mpr
      ⟨quotient_mem w q j,quotient_mem u v k⟩, Prod.ext (Nat.mul_div_cancel' j) (Nat.mul_div_cancel' k)⟩
  have t := (card_le_card b).trans (card_union_le _ _)
  rw [box_card,Nat.sub_mul] at t
  have q : 4*M.card ≤ 3*(x*y) := mult_total _ _ h
  have v := Nat.mul_le_mul_right y (Nat.div_mul_le_self x 16)
  have a := Nat.mul_le_mul_right y (Nat.div_le_self x 16)
  constructor
  · have w : (x/16*16)*y=x/16*y*16 := by ring
    omega
  exact (card_filter_le _ _).trans (by rw [box_card]; gcongr; omega)
end ConeCount
