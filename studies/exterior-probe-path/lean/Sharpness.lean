import Tail

/-! Sharpness of the path length by adjoining sites in increasing order. -/
noncomputable section
open Polynomial Lagrange Finset
namespace Exterior

variable {d : ℕ} {x y : Fin d → ℝ} {z A B : ℝ} {h : ℝ → ℝ} {D : Finset ℝ}
open Filter

def Rich (D : Finset ℝ) (h : ℝ → ℝ) (z : ℝ) (d : ℕ) :=
  ∀ k ≤ d * (D.card - d), ∃ a, 0 ≤ a ∧ ∃ x : Fin d → ℝ, Solo D h a z x ∧ level D x = k

theorem solo_of_strict (hx : Design D x)
    (ht : ∀ y ∈ menu D d, y ≠ x → radius h A x z < radius h A y z) :
    Solo D h A z x := by
  constructor
  · refine ⟨hx,fun y hy => ?_⟩
    rcases eq_or_ne y x with rfl | h
    · exact le_rfl
    exact (ht y (mem_menu.mpr hy) h).le
  · intro y hy
    exact by_contra fun h => (ht y (mem_menu.mpr hy.1) h).not_ge (hy.2 _ hx)

theorem solo_strict (hs : Solo D h A z x) (hy : Design D y) (hne : y ≠ x) :
    radius h A x z < radius h A y z := by
  refine (hs.1.2 y hy).lt_of_ne fun he => hne (hs.2 y ?_)
  exact ⟨hy,fun w hw => he.ge.trans (hs.1.2 _ hw)⟩

theorem eventually_top (h : ℝ → ℝ) (hz : ExteriorTo D z) (hx : Design D x)
    (hl : level D x = d * (D.card - d)) :
    ∀ᶠ a : ℝ in atTop, Solo D h a z x := by
  apply Eventually.mono (eventually_all_finset (menu D d)
    (p := fun y a => y ≠ x → radius h a x z < radius h a y z) |>.mpr ?_)
    (fun _ h => solo_of_strict hx h)
  intro y hy
  have hd := mem_menu.mp hy
  by_cases he : y = x
  · exact Eventually.of_forall fun _ hn => (hn he).elim
  have hm (i : Fin d) : y i ≤ x i := by
    apply (rank_order (hd.2 i) (hx.2 i)).mp
    rw [level_full hx hl]
    exact (rank_bounds hd i).2
  have h₀ : factor x z < factor y z := by
    refine prod_lt_prod₀ (fun i _ => sub_pos.mpr (overlap hx hz i))
      (fun i _ => sub_le_sub_left (hm i) z) ?_
    by_contra! hn
    exact he (funext fun i => le_antisymm (hm i) (by linarith [hn i (mem_univ _)]))
  filter_upwards [eventually_gt_atTop ((radius h 0 x z - radius h 0 y z) /
    (factor y z - factor x z))] with a ha _
  have hi := (div_lt_iff₀ (sub_pos.mpr h₀)).mp ha
  unfold radius at hi ⊢
  linarith

theorem inserted (hx : Design D x) {b : ℝ} (hb : ExteriorTo D b) :
    Design (insert b D) x ∧ level (insert b D) x = level D x ∧
      ∀ r, radius (Function.update h b r) A x z = radius h A x z := by
  refine ⟨⟨hx.1,fun i => mem_insert_of_mem (hx.2 i)⟩,?_,?_⟩
  · apply sum_congr rfl
    intro i _
    rw [rankOf,filter_insert,ite_eq_right (hb _ (hx.2 i)).not_gt]
    rfl
  intro r
  unfold radius
  apply congrArg
  apply sum_congr rfl
  intro i _
  rw [Function.update_of_ne (hb _ (hx.2 i)).ne]

theorem keep_old {b : ℝ} (hb : ExteriorTo D b) (hz : ExteriorTo (insert b D) z)
    (hh : ∀ v ∈ D, 0 < h v) (ha : 0 ≤ A) (hs : Solo D h A z x) :
    ∀ᶠ r : ℝ in atTop, Solo (insert b D) (Function.update h b r) A z x := by
  have hg := inserted (h:=h) (A:=A) (z:=z) hs.1.1 hb
  apply Eventually.mono (eventually_all_finset (menu (insert b D) d)
    (p := fun y r => y ≠ x → radius (Function.update h b r) A x z <
      radius (Function.update h b r) A y z) |>.mpr ?_) (fun _ h₁ => solo_of_strict hg.1 h₁)
  intro y hy
  have hd := mem_menu.mp hy
  by_cases he : ∃ i, y i = b
  · obtain ⟨i,hi⟩ := he
    have hp := amplify hd.1 (overlap hd hz) i
    filter_upwards [eventually_gt_atTop (radius h A x z / |weight y i z|),
      eventually_gt_atTop (0:ℝ)] with r hr hr' _
    rw [hg.2.2 r]
    have hn (j : Fin d) (_ : j ∈ univ) : 0 ≤
        Function.update h b r (y j) * |weight y j z| := by
      refine mul_nonneg ?_ (abs_nonneg _)
      rcases mem_insert.mp (hd.2 j) with hj | hj
      · rw [hj,Function.update_self]
        exact hr'.le
      rw [Function.update_of_ne (hb _ hj).ne]
      exact (hh _ hj).le
    have hlo := single_le_sum hn (mem_univ i)
    rw [hi,Function.update_self] at hlo
    have hw := mul_nonneg ha (factor_pos (overlap hd hz)).le
    exact ((div_lt_iff₀ hp).mp hr).trans_le
      (hlo.trans (le_add_of_nonneg_left hw))
  · push Not at he
    have hy' : Design D y := ⟨hd.1,fun i => (mem_insert.mp (hd.2 i)).resolve_left (he i)⟩
    refine Eventually.of_forall fun r hn => ?_
    rw [hg.2.2 r,(inserted hy' hb).2.2 r]
    exact solo_strict hs hy' hn

theorem final_window (hz : ExteriorTo D z) (hh : ∀ a ∈ D, 0 < h a)
    (ha : 0 ≤ A) (hs : Solo D h A z x)
    {s : ℕ} (hn : D.card = d + s + 1)
    (he : ∀ i, rankOf D (x i) = i.val + s) :
    ∀ k, d*s ≤ k → k ≤ d*(D.card-d) →
      ∃ a, 0 ≤ a ∧ ∃ y : Fin d → ℝ, Solo D h a z y ∧ level D y = k := by
  have hl : level D x = d*s := by simp [level,he]
  obtain ⟨y,hy,hy'⟩ := top_design (D:=D) (d:=d) (by omega)
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop A).and (eventually_top h hz hy hy')).exists
  have hw (c : ℝ) (hc : c ∈ Set.Icc A b) (u : Fin d → ℝ) (hu : Optimal D h c z u) :
      Window D s u := by
    intro i
    refine ⟨?_,by have h₀ := (rank_bounds hu.1 i).2; omega⟩
    rw [← he]
    rcases hc.1.eq_or_lt with rfl | h
    · rw [hs.2 u hu]
    · exact (rank_order (hs.1.1.2 i) (hu.1.2 i)).mpr
        (design_path hs.1 hu hz (fun a h => (hh a h).le) ha h i)
  intro k hk hk'
  rcases hk.eq_or_lt with rfl | h₀
  · exact ⟨A,ha,x,hs,hl⟩
  rcases hk'.eq_or_lt with rfl | h₁
  · exact ⟨b,ha.trans hb.le,y,hb',hy'⟩
  exact fill_window hz hh ha hb.le hs.1 hb'.1 (by omega) hw (hl.trans_lt h₀) (h₁.trans_eq hy'.symm)

theorem extend_rich {b : ℝ} (hb : ExteriorTo D b) (hz : ExteriorTo (insert b D) z)
    (hh : ∀ v ∈ D, 0 < h v) (hd : d ≤ D.card) (hr : Rich D h z d) :
    ∃ f : ℝ → ℝ, (∀ v ∈ insert b D, 0 < f v) ∧ Rich (insert b D) f z d := by
  let n := d * (D.card - d)
  have hkeep : ∀ᶠ r : ℝ in atTop, ∀ k ∈ range (n+1), ∃ a, 0 ≤ a ∧ ∃ x : Fin d → ℝ,
      Solo (insert b D) (Function.update h b r) a z x ∧ level D x = k ∧ Design D x := by
    apply (eventually_all_finset _).mpr
    intro k hk
    obtain ⟨a,ha,x,hx,hl⟩ := hr k (Nat.le_of_lt_succ (mem_range.mp hk))
    filter_upwards [keep_old hb hz hh ha hx] with r hkeep
    exact ⟨a,ha,x,hkeep,hl,hx.1.1⟩
  obtain ⟨r,hr',hkeep'⟩ := ((eventually_gt_atTop (0:ℝ)).and hkeep).exists
  let f := Function.update h b r
  have hf (v : ℝ) (hv : v ∈ insert b D) : 0 < f v := by
    unfold f
    rcases mem_insert.mp hv with rfl | hv
    · rwa [Function.update_self]
    rw [Function.update_of_ne (hb _ hv).ne]
    exact hh v hv
  refine ⟨f,hf,fun k hk => ?_⟩
  by_cases hkn : k ≤ n
  · obtain ⟨a,ha,x,hx,hl,hdx⟩ := hkeep' k (mem_range.mpr (Nat.lt_succ_of_le hkn))
    exact ⟨a,ha,x,hx,((inserted (h:=h) (A:=a) (z:=z) hdx hb).2.1.trans hl)⟩
  obtain ⟨a,ha,x,hx,hl,hdx⟩ := hkeep' n (mem_range.mpr (Nat.lt_succ_self _))
  have hnb : b ∉ D := fun hb' => lt_irrefl _ (hb b hb')
  refine final_window hz hf ha hx (s:=D.card-d) ?_ ?_ k (le_of_not_ge hkn) hk
  · rw [card_insert_of_notMem hnb]
    omega
  intro i
  rw [rankOf,filter_insert,ite_eq_right (hb _ (hdx.2 i)).not_gt]
  exact level_full hdx hl i

/-- Every ordered grid realizes the full path complexity for some positive error bars. -/
theorem sharp_path (hd : d ≤ D.card) (hz : ExteriorTo D z) :
    ∃ h : ℝ → ℝ, (∀ a ∈ D, 0 < h a) ∧ Rich D h z d := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases hd.eq_or_lt with he | ht
    · obtain ⟨x,hx⟩ := best (fun _ => 1) 0 z hd
      refine ⟨fun _ => 1,fun _ _ => zero_lt_one,fun k hk => ?_⟩
      rw [he,Nat.sub_self,mul_zero] at hk
      have hl (u : Fin d → ℝ) (hu : Design D u) : level D u = 0 := by
        have h₀ := level_cap hu
        rw [← he,Nat.sub_self,mul_zero] at h₀
        exact Nat.eq_zero_of_le_zero h₀
      refine ⟨0,le_rfl,x,level_unique hz (fun _ _ => zero_le_one) le_rfl hx ?_,?_⟩
      · exact fun y hy => (hl y hy.1).trans (hl x hx.1).symm
      · exact (hl x hx.1).trans (Nat.eq_zero_of_le_zero hk).symm
    have hne := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ht)
    let b := D.max' hne
    have hb : b ∈ D := max'_mem D hne
    have hd' : d ≤ (D.erase b).card := by
      have hc := card_erase_add_one hb
      omega
    have hz' : ExteriorTo (D.erase b) z := fun a h => hz a (mem_erase.mp h).2
    obtain ⟨h,hh,hr⟩ := ih _ (erase_ssubset hb) hd' hz'
    have he : ExteriorTo (D.erase b) b := fun a h =>
      (le_max' D _ (mem_erase.mp h).2).lt_of_ne (mem_erase.mp h).1
    have h₀ : insert b (D.erase b) = D := insert_erase hb
    have hz'' : ExteriorTo (insert b (D.erase b)) z := by rwa [h₀]
    simpa only [h₀] using extend_rich he hz'' hh hd' hr

end Exterior
