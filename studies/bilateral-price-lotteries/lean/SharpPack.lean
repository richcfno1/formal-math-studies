import Five

/-! A five-price menu requiring all five claims in the reweighting test.
Integer tables are upper bounds on cumulative demand in thousandths. -/

namespace Trade.Example
noncomputable section

def loc : ℕ → ℕ
  | 0 => 0
  | 1 => 10
  | 2 => 313
  | 3 => 500
  | 4 => 687
  | 5 => 990
  | _ => 1000

def prices (i : ℕ) := (loc i : ℝ)/1000

def bound (t i : ℕ) : ℕ :=
  match t, i with
  | 0,_ | _,0 => 0
  | _,1 => 32
  | 1,2 => 394
  | 1,3 => 559
  | 1,4 => 694
  | 1,_ => 697
  | _,2 => 414
  | 2,3 => 585
  | 2,4 => 947
  | 2,_ => 953
  | _,3 => 604
  | 3,4 => 967
  | 3,_ => 979
  | _,4 => 986
  | _,_ => 999

set_option maxRecDepth 5000 in
theorem location_table :
    (∀ i j : Fin 7, i ≤ j → loc i ≤ loc j) ∧
    (∀ i : Fin 6, loc (i.val+1) ≤ 303 + loc i) := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem demand_table :
    (∀ (t : Fin 5) (i : Fin 6), bound t i ≤ 1000) ∧
    (∀ (t : Fin 4) (i j k : Fin 6), i ≤ j → j < k →
      (1000 + bound t i) * (loc (k.val+1) - loc j) ≤
        303000 + bound (t.val+1) k * (loc (k.val+1) - loc j)) := by
  decide +kernel

theorem grid : Grid 6 prices := by
  refine ⟨by norm_num [prices,loc],by norm_num [prices,loc],?_⟩
  intro i j hij hj
  have h : loc i ≤ loc j := location_table.1 ⟨i,by omega⟩ ⟨j,by omega⟩ hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem gaps : Gaps 5 prices (303/1000) := by
  intro i hi
  have h : loc (i+1) ≤ 303 + loc i := location_table.2 ⟨i,by omega⟩
  have hh : (loc (i+1) : ℝ) ≤ 303 + loc i := by exact_mod_cast h
  unfold prices
  linarith

theorem pack_bound {i t : ℕ} {x : ℝ} (hi : i ≤ 5) (ht : t ≤ 4)
    (w : Pack prices (303/1000) i t x) : 1000*x ≤ bound t i := by
  induction w with
  | nil => norm_num [bound]
  | @add i j k t x y w hij c ih =>
    have hjk := c.lt
    have hm : loc j ≤ loc (k+1) :=
      location_table.1 ⟨j,by omega⟩ ⟨k+1,by omega⟩ (show j ≤ k+1 by omega)
    have hb : (1000 + bound t i) * (loc (k+1) - loc j) ≤
        303000 + bound (t+1) k * (loc (k+1) - loc j) :=
      demand_table.2 ⟨t,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ hij hjk
    have he := (Nat.cast_le (α := ℝ)).mpr hb
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hm,Nat.cast_ofNat] at he
    have h1 := ih (by omega) (by omega)
    have h2 := c.bound
    have hp := c.span_pos
    unfold span prices at hp h2
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right h1 hp.le,h2,he]

theorem four : Short 5 prices (303/1000) 4 := by
  intro i t x hi ht w
  have hb : bound t i ≤ 1000 := demand_table.1 ⟨t,by omega⟩ ⟨i,by omega⟩
  have hh : (bound t i : ℝ) ≤ 1000 := by exact_mod_cast hb
  linarith [pack_bound hi ht w]

theorem need_five : ¬ Reweight 5 prices (303/1000) := by
  intro h
  have hp := (h.test grid).2.2
  have h1 : Claim prices (303/1000) 0 1 (31/1000) := by
    constructor <;> norm_num [span,prices,loc]
  have h2 : Claim prices (303/1000) 1 2 (381/1000) := by
    constructor <;> norm_num [span,prices,loc]
  have h3 : Claim prices (303/1000) 2 3 (189/1000) := by
    constructor <;> norm_num [span,prices,loc]
  have h4 : Claim prices (303/1000) 3 4 (381/1000) := by
    constructor <;> norm_num [span,prices,loc]
  have h5 : Claim prices (303/1000) 4 5 (31/1000) := by
    constructor <;> norm_num [span,prices,loc]
  have w := ((((Pack.nil.add le_rfl h1).add le_rfl h2).add le_rfl h3).add le_rfl h4).add le_rfl h5
  have := hp le_rfl w
  norm_num at this

end
end Trade.Example
