import Weights

noncomputable section
namespace ConeCount
open Finset


open Real

variable {n : ℕ} {d : ℝ}

def segments (p : Part n) : Chain := (recover p).choose

theorem segment_spec (p : Part n) :
    Good (segments p) ∧ path (segments p) = p.1 ∧ mass (segments p) = n :=
  (recover p).choose_spec

def coding (p : Part n) : Finset Edge := (segments p).toFinset

theorem coding_inj (n : ℕ) : Function.Injective (coding (n := n)) := by
  intro p q eq
  obtain ⟨a,b,_⟩ := segment_spec p
  obtain ⟨u,v,_⟩ := segment_spec q
  apply Subtype.ext
  rw [← b,← v,a.set_inj u eq]

theorem coding_field (p : Part n) : coding p ∈ (field n).powerset := by
  obtain ⟨a,_,c⟩ := segment_spec p
  apply mem_powerset.mpr
  intro e he
  have z := List.mem_toFinset.mp he
  have v := a.1 e z
  obtain ⟨u,w⟩ := edge_le z
  exact mem_product.mpr ⟨mem_Ioc.mpr ⟨v.1,u.trans ((width_le a).trans c.le)⟩,
    mem_Ioc.mpr ⟨v.2,w.trans ((height_le a).trans c.le)⟩⟩

theorem count_bound (hd : 0 < d) (n : ℕ) :
    (count n:ℝ) ≤ exp (d^4*(2*n)+sizeLog n/d^2+16/d^2*sizeLog n) := by
  let _ := Fintype.ofFinite (Part n)
  let S := (univ : Finset (Part n)).image coding
  let L := d^4*(2*n)+sizeLog n/d^2
  have h : S ⊆ (field n).powerset := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact coding_field p
  have a : S.card = count n := by
    rw [count,Nat.card_eq_fintype_card,← card_univ]
    exact card_image_of_injective _ (coding_inj n)
  rw [exp_add]
  calc
    _ = ∑ _s ∈ S, (1:ℝ) := by simp [a]
    _ ≤ ∑ s ∈ S, exp L * exp (-(∑ e ∈ s, price d e)) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨p,_,rfl⟩ := mem_image.mp hs
      rw [← exp_add,← exp_zero,exp_le_exp]
      obtain ⟨g,_,v⟩ := segment_spec p
      exact sub_nonneg.mpr (total_price hd g v)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos L).le
      apply le_trans _ (partition_sum hd n)
      exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (exp_pos _).le)

theorem optimized (hd : 0 < d) (hn : 16 ≤ n) (h : d^6*n = sizeLog n) :
    growth n ≤ 19*(d^4*n) := by
  have p := (positive hn).1
  have a : 0 < (count n : ℝ) := by positivity
  apply ((log_le_iff_le_exp a).mpr (count_bound hd n)).trans
  rw [← h]
  exact le_of_eq (by field_simp; ring)

theorem upper {n : ℕ} (hn : 16 ≤ n) :
    (growth n)^3 ≤ 19^3 * ((n:ℝ)*(sizeLog n)^2) := by
  let u := sizeLog n / n
  have p : 0 < n := by omega
  have t := size_pos n
  have w : 0 < u := by unfold u; positivity
  let d := exp (log u/6)
  have a : d^6*n = sizeLog n := by
    unfold d
    rw [← exp_natCast_mul,show ((6:ℕ):ℝ)*(log u/6)=log u by push_cast; ring,exp_log w]
    exact div_mul_cancel₀ _ (by positivity)
  have z := (positive hn).2
  calc
    _ ≤ (19*(d^4*n))^3 := by gcongr; exact optimized (exp_pos _) hn a
    _ = _ := by rw [← a]; ring

end ConeCount
