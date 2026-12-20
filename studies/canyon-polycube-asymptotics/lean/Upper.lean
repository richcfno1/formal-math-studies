import Forms

open Finset
namespace Canyon

def leftover (n : ℕ) := (Icc 3 n).biUnion fun l => band l n

theorem leftover_bound (n : ℕ) : ((leftover n).card:ℝ)*q^n ≤ 4*((n:ℝ)+1)^2 := by
  have g : ∀ l ∈ Icc 3 n, ((band l n).card:ℝ)*q^n ≤ 4*((n:ℝ)+1) := by
    intro l hl
    have e := (mem_Icc.mp hl).1
    have w := mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α:=ℝ)).mpr (band_size l n)) (pow_nonneg qpos.le n)
    simp only [mult,show l ≠ 0 by omega,ite_false,Nat.cast_mul,Nat.cast_ofNat] at w
    linarith [large_l _ n e]
  apply (family_bound _ (s:=leftover n) (Subset.refl _) g).trans
  have u : ((Icc 3 n).card:ℝ) ≤ n+1 := by
    rw [Nat.card_Icc]
    exact_mod_cast (Nat.sub_le (n+1) 3)
  apply (mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ 4*(n+1))).trans
  exact le_of_eq (by ring)

theorem reflect_mem {x y : Line} {n : ℕ} (h : (x,y) ∈ rect n) : (y,x) ∈ rect n := by
  obtain ⟨p,t,g,r,e,u⟩ := mem_rect.mp h
  exact mem_rect.mpr ⟨t,p,r,g,e.symm,(vol_sym _ _).trans u⟩

theorem thin {x y : Line} {n : ℕ} (h : (x,y) ∈ rect n) (s : x.length ≤ 2) :
    ∃ l ≤ n, (x,y) ∈ band l n ∧ (y,x) ∈ band l n := by
  have r := (mem_lines.mp (mem_product.mp (mem_filter.mp h).1).1).2.2
  obtain ⟨p,t,g,_,e,u⟩ := mem_rect.mp h
  cases x with
  | nil => contradiction
  | cons a x =>
    cases x with
    | nil =>
      simp [peak] at e
      subst a
      rw [single_vol] at u
      have w := (mem_strips (l:=0)).mpr ⟨t,u⟩
      exact ⟨0,Nat.zero_le _,mem_biUnion.mpr ⟨y,w,by simp [forms]⟩,
        mem_biUnion.mpr ⟨y,w,by simp [forms]⟩⟩
    | cons b x =>
      have z : x = [] := by simpa using s
      subst x
      simp [peak] at e
      simp [pos] at p
      have ha : a ≤ n := r a (by simp)
      have hb : b ≤ n := r b (by simp)
      rcases le_total a b with w|w
      · rw [max_eq_right w] at e
        subst b
        rw [(double_vol _ _).2] at u
        have v := (mem_strips (l:=a)).mpr ⟨t,u⟩
        exact ⟨a,ha,mem_biUnion.mpr ⟨y,v,by simp [forms,show a≠0 by omega]⟩,
          mem_biUnion.mpr ⟨y,v,by simp [forms,show a≠0 by omega]⟩⟩
      · rw [max_eq_left w] at e
        subst a
        rw [(double_vol _ _).1] at u
        have v := (mem_strips (l:=b)).mpr ⟨t,u⟩
        exact ⟨b,hb,mem_biUnion.mpr ⟨y,v,by simp [forms,show b≠0 by omega]⟩,
          mem_biUnion.mpr ⟨y,v,by simp [forms,show b≠0 by omega]⟩⟩

theorem main_upper (n : ℕ) :
    (rect n).card ≤ 2*ways 0 n + 4*ways 1 n + 4*ways 2 n + (leftover n).card + (wide n).card := by
  have k : rect n ⊆ band 0 n ∪ band 1 n ∪ band 2 n ∪ leftover n ∪ wide n := by
    rintro ⟨x,y⟩ h
    by_cases u : 3 ≤ x.length ∧ 3 ≤ y.length
    · exact mem_union_right _ (mem_filter.mpr ⟨h,u⟩)
    have e : ∃ l ≤ n, (x,y) ∈ band l n := by
      by_cases z : x.length ≤ 2
      · obtain ⟨l,r,w,_⟩ := thin h z
        exact ⟨l,r,w⟩
      obtain ⟨l,r,_,w⟩ := thin (reflect_mem h) (by omega)
      exact ⟨l,r,w⟩
    obtain ⟨l,r,w⟩ := e
    simp only [mem_union]
    rcases lt_or_ge l 3 with f|f
    · interval_cases l <;> tauto
    · exact Or.inl (Or.inr (mem_biUnion.mpr ⟨l,mem_Icc.mpr ⟨f,r⟩,w⟩))
  apply (card_le_card k).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    (by simpa [mult,mul_comm] using band_size 0 n)
    (by simpa [mult,mul_comm] using band_size 1 n))) (by simpa [mult,mul_comm] using band_size 2 n)

noncomputable def base (n : ℕ) : ℝ := 2*ways 0 n + 4*ways 1 n + 4*ways 2 n

theorem main_estimate (n : ℕ) :
    |((rect n).card:ℝ) - base n| * q^n ≤ 20*((n:ℝ)+1)^4 := by
  rw [← abs_of_nonneg (pow_nonneg qpos.le n),← abs_mul,abs_le]
  have g := mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (main_lower n)) (pow_nonneg qpos.le n)
  have h := mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α:=ℝ)).mpr (main_upper n)) (pow_nonneg qpos.le n)
  have e : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^4 := pow_le_pow_right₀ (by simp) (by decide)
  push_cast at g h
  unfold base
  constructor
  · linarith [bad_bound 0 n (by omega),bad_bound 1 n (by omega),bad_bound 2 n (by omega)]
  · linarith [leftover_bound n,wide_bound n]

end Canyon
