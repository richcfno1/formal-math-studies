import Mass

open Finset
namespace Canyon


def wide (v : ℕ) := (rect v).filter fun p => 3 ≤ p.1.length ∧ 3 ≤ p.2.length
def sized (v i j : ℕ) := (wide v).filter fun p => p.1.length=i ∧ p.2.length=j

theorem sized_bound (v i j : ℕ) (hi : i ≤ v) :
    ((sized v i j).card : ℝ)*q^v ≤ 16*((v:ℝ)^2+1) := by
  by_cases h : (sized v i j).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨⟨u,w⟩,hw⟩ := h
  simp only [sized,wide,mem_filter] at hw
  have e := suppress (i:=i) (j:=j) (by omega) (by omega)
  let f := fun p : Pair => trim p.1 + p.2.sum + (i-1)*(j-1)
  have g : sized v i j ⊆ box v i ×ˢ box v j := by
    rintro ⟨x,y⟩ ht
    simp only [sized,wide,rect,mem_filter,mem_product,mem_box,mem_lines] at *
    exact ⟨⟨ht.2.1,ht.1.1.1.1.2⟩,ht.2.2,ht.1.1.1.2.2⟩
  have r : ∀ p ∈ sized v i j, f p ≤ v := by
    rintro ⟨x,y⟩ ht
    simp only [sized,wide,mem_filter,mem_rect] at ht
    obtain ⟨⟨⟨p,z,a,_,d,hv⟩,_⟩,rfl,rfl⟩ := ht
    rw [← hv]
    exact broad_bound p z a d
  apply (mass_bound g r).trans
  rw [sum_product]
  simp only [f,pow_add,← sum_mul,← mul_sum]
  have qt := qpos
  calc
    _ ≤ (((v:ℝ)*i+1)*2^i)*2^j*q^((i-1)*(j-1)) := by
      gcongr
      · exact trim_mass _ _
      · exact basic_mass _ _
    _ = (2^i*2^j*q^((i-1)*(j-1)))*((v:ℝ)*i+1) := by ring
    _ ≤ _ := by rw [sq];gcongr

theorem wide_bound (v : ℕ) :
    ((wide v).card : ℝ)*q^v ≤ 16*((v:ℝ)+1)^4 := by
  let t := range (v+1) ×ˢ range (v+1)
  have g : wide v ⊆ t.biUnion fun p => sized v p.1 p.2 := by
    rintro ⟨x,y⟩ h
    have b := (mem_filter.mp (mem_filter.mp h).1).1
    have ⟨z,w⟩ := mem_product.mp b
    refine mem_biUnion.mpr ⟨(x.length,y.length),?_,mem_filter.mpr ⟨h,rfl,rfl⟩⟩
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_lines.mp z).1),
      mem_range.mpr (Nat.lt_succ_of_le (mem_lines.mp w).1)⟩
  apply (family_bound _ g (n:=v) (c:=16*((v:ℝ)^2+1))
    (fun p h => sized_bound _ _ _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).1)))).trans
  simp only [t,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  nlinarith [show (0:ℝ) ≤ v^3 by positivity,show (0:ℝ) ≤ v^2 by positivity]

theorem cost_mass (l v : ℕ) (h : 3 ≤ l) :
    (∑ a ∈ Icc 1 v, q^(a+min l a)) ≤ 1 := by
  have u : (∑ a ∈ Icc 1 v, q^(a+min l a)) ≤
      (∑ a ∈ Icc 1 (v+2), q^(a+3)) +
       (q^2-q^4)+(q^4-q^5) := by
    have g : Icc 1 v ⊆ Icc 1 (v+2) := Icc_subset_Icc le_rfl (by omega)
    apply (sum_le_sum_of_subset_of_nonneg g
      (fun _ _ _ => pow_nonneg qpos.le _)).trans
    have e : Icc 1 (v+2) = insert 1 (insert 2 (Icc 3 (v+2))) := by ext; simp; omega
    rw [e,sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),sum_insert (by simp)]
    have r : (∑ a ∈ Icc 3 (v+2), q^(a+min l a)) ≤
        ∑ a ∈ Icc 3 (v+2), q^(a+3) := by
      apply sum_le_sum
      intro j hj
      rw [mem_Icc] at hj
      exact decline (by omega)
    rw [min_eq_right (show 1 ≤ l by omega),
      min_eq_right (show 2 ≤ l by omega)]; norm_num;linarith
  apply u.trans
  simp_rw [pow_add,← sum_mul]
  have g := geom (v+2)
  have p := pow_nonneg qpos.le (v+2)
  unfold q at *
  linarith

theorem large_l (l n : ℕ) (h : 3 ≤ l) : (ways l n:ℝ)*q^n ≤ n+1 := by
  let F := fun i => (box n i).filter fun x => cost l x = n
  have s : strips l n ⊆ (range (n+1)).biUnion F := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨j,hj,hu⟩ := mem_biUnion.mp h1
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hu,h2⟩⟩
  have e : ∀ i ∈ range (n+1), ((F i).card:ℝ)*q^n ≤ 1 := by
    intro i _
    apply (mass_bound (f:=cost l) (filter_subset _ (box n i))
      (fun _ hh => (mem_filter.mp hh).2.le)).trans
    unfold cost
    rw [box_mass]
    exact pow_le_one₀ (sum_nonneg fun _ _ => pow_nonneg qpos.le _) (cost_mass l n h)
  simpa only [ways,card_range,Nat.cast_add,Nat.cast_one,mul_one] using family_bound F s e

end Canyon
