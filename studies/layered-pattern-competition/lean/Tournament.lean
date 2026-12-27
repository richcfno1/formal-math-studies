import Stars

/-! Reduction to layer profiles, with inversion costs on tournaments. -/
noncomputable section
open Classical
namespace Layer

variable {I : Type} (D : Digraph I) (t : ℝ) (w : I → ℝ)

structure Carries (s : Finset I) : Prop where
  pos : ∀ x ∈ s, 0 < w x
  zero : ∀ x ∉ s, w x = 0

def Complete (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D.arc i j ∨ D.arc j i

theorem carries_nn {s : Finset I} (h : Carries w s) (x : I) : 0 ≤ w x := by
  by_cases hx : x ∈ s
  · exact (h.pos x hx).le
  · exact (h.zero x hx).ge

theorem merge_carries {s : Finset I} (h : Carries w s) {i j : I}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    Carries (merge w i j) (s.erase j) := by
  constructor
  · intro x hx
    obtain ⟨h₀,hx⟩ := Finset.mem_erase.mp hx
    by_cases he : x = i
    · subst x
      simpa [merge,shift,hij] using add_pos (h.pos i hi) (h.pos j hj)
    · simpa [merge,shift,he,h₀] using h.pos x hx
  · intro x hx
    by_cases he : x = j
    · subst x
      simp [merge,shift,hij.symm]
    · have hs : x ∉ s := fun h₀ => hx (Finset.mem_erase.mpr ⟨he,h₀⟩)
      have he' : x ≠ i := fun e => hs (e ▸ hi)
      simp [merge,shift,he,he',h.zero x hs]

def pairStar (i j : I) : ℝ := w i * (w j * (w j * starKernel D t i j j))

def inversion (i j : I) : ℝ :=
  if D.arc i j then (1 - t) * w i * w j * max (w i - w j) 0 else 0

def charge (i j : I) := pairStar D t w i j + inversion D t w i j

theorem charge_self (i : I) : charge D t w i i = 0 := by
  simp [charge,pairStar,starKernel,inversion,no_loop]

theorem charge_pair {i j : I} (h : D.arc i j ∨ D.arc j i) (ho : w i ≤ w j) :
    charge D t w i j + charge D t w j i = w i * (w j)^2 + t * (w i)^2 * w j := by
  rcases h with h | h <;>
    simp [charge,pairStar,starKernel,inversion,apart_self,h,D.asym h,
      max_eq_left (sub_nonneg.mpr ho),max_eq_right (sub_nonpos.mpr ho)] <;> ring

theorem inversion_nn (ht : t ≤ 1) (hw : ∀ x, 0 ≤ w x) (i j : I) :
    0 ≤ inversion D t w i j := by
  unfold inversion
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (hw i)) (hw j))
      (le_max_right _ _)
  · exact le_rfl

def charges (s : Finset I) := ∑ i ∈ s, ∑ j ∈ s, charge D t w i j

theorem charge_erase {s : Finset I} {i : I} (hi : i ∈ s) :
    charges D t w s = charges D t w (s.erase i) +
      ∑ j ∈ s.erase i, (charge D t w i j + charge D t w j i) := by
  rw [charges,← Finset.add_sum_erase s _ hi]
  rw [← Finset.add_sum_erase s (charge D t w i) hi,charge_self]
  have h₀ : (∑ x ∈ s.erase i, ∑ y ∈ s, charge D t w x y) =
      ∑ x ∈ s.erase i, (charge D t w x i + ∑ y ∈ s.erase i, charge D t w x y) :=
    Finset.sum_congr rfl fun x _ => (Finset.add_sum_erase s (charge D t w x) hi).symm
  rw [h₀,Finset.sum_add_distrib,Finset.sum_add_distrib,charges]
  ring

theorem tournament_profile (s : Finset I) (hc : Complete D s) (hw : ∀ i ∈ s, 0 < w i) :
    ∃ l, Good l ∧ l.length = s.card ∧ l.sum = ∑ i ∈ s, w i ∧
      sq l = ∑ i ∈ s, (w i)^2 ∧ charges D t w s = value t l := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[],by simp [Good,sq,charges,value]⟩
    obtain ⟨i,hi,ho⟩ := Finset.exists_min_image s w hs
    have hs' := Finset.erase_subset i s
    obtain ⟨l,hl,hn,hm,hq,hv⟩ := ih _ (Finset.erase_ssubset hi)
      (fun x hx y hy => hc x (hs' hx) y (hs' hy)) (fun x hx => hw x (hs' hx))
    refine ⟨w i :: l,List.forall_mem_cons.mpr ⟨hw i hi,hl⟩,?_,?_,?_,?_⟩
    · rw [List.length_cons,hn,Finset.card_erase_add_one hi]
    · rw [List.sum_cons,hm,Finset.add_sum_erase _ _ hi]
    · rw [sq,hq,Finset.add_sum_erase s (fun x => (w x)^2) hi]
    · rw [value,hv.symm,hm,hq,charge_erase D t w hi]
      rw [add_assoc,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply congrArg
      refine Finset.sum_congr rfl fun j hj => ?_
      exact charge_pair D t w (hc i hi j (hs' hj) (Finset.mem_erase.mp hj).1.symm) (ho j (hs' hj))

variable [Fintype I]

theorem score_pairs {s : Finset I} (hc : Complete D s) (hw : Carries w s) :
    starScore D t w = ∑ x ∈ s, ∑ y ∈ s, pairStar D t w x y := by
  unfold starScore
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun i _ hi => show w i * leaves D t w i = 0 by rw [hw.zero i hi,zero_mul])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [leaves,Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun i _ hi => show w x * (w i * ∑ y, w y * starKernel D t x i y) = 0 by
      rw [hw.zero i hi,zero_mul,mul_zero])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have aux (j : I) (_ : j ∈ Finset.univ) (hne : j ≠ i) :
      w j * starKernel D t x i j = 0 := by
    by_cases hj : j ∈ s
    · have ha : ¬Apart D i j := fun ha =>
        (hc i hi j hj hne.symm).elim ha.1 ha.2
      simp [starKernel,ha]
    · rw [hw.zero j hj,zero_mul]
  rw [Finset.sum_eq_single i aux (by simp),pairStar]

theorem tournament_cost {s : Finset I} (hc : Complete D s) (hw : Carries w s) :
    starScore D t w + (∑ i ∈ s, ∑ j ∈ s, inversion D t w i j) = charges D t w s := by
  simp only [score_pairs D t w hc hw,charges,charge,Finset.sum_add_distrib]

theorem supports_sum {s : Finset I} (hw : Carries w s) :
    (∑ i ∈ s, w i) = ∑ i, w i :=
  Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hw.zero i hi

theorem reduction_step (ht : 0 < t) (ht' : t ≤ 1) (s : Finset I) (hw : Carries w s) :
    ∃ l, Good l ∧ l.length ≤ s.card ∧ l.sum = ∑ i, w i ∧ starScore D t w ≤ value t l := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hc : Complete D s
    · obtain ⟨l,hl,hn,hm,_,hv⟩ := tournament_profile D t w s hc hw.pos
      refine ⟨l,hl,hn.le,hm.trans (supports_sum w hw),?_⟩
      rw [← hv,← tournament_cost D t w hc hw]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        inversion_nn D t w ht' (carries_nn w hw) i j)
    unfold Complete at hc
    push Not at hc
    obtain ⟨i,hi,j,hj,hne,h⟩ := hc
    have lift (i j : I) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
        (h₀ : starScore D t w ≤ starScore D t (merge w i j)) :
        ∃ l, Good l ∧ l.length ≤ s.card ∧ l.sum = ∑ i, w i ∧ starScore D t w ≤ value t l := by
      obtain ⟨l,hl,hn,hm,hv⟩ := ih _ (Finset.erase_ssubset hj) _
        (merge_carries w hw hi hj hne)
      exact ⟨l,hl,hn.trans (Finset.card_le_card (Finset.erase_subset _ _)),
        hm.trans (merge_mass w i j), h₀.trans hv⟩
    have h₁ := le_add_of_nonneg_right (a := starScore D t w)
      (mul_nonneg (mul_pos (hw.pos i hi) (hw.pos j hj)).le
        (curvature_nn D t w ht (i := i) (j := j) h (carries_nn w hw)))
    rcases merge_gain D t w h (hw.pos i hi) (hw.pos j hj) with hg | hg
    · exact lift i j hi hj hne (h₁.trans hg)
    · exact lift j i hj hi hne.symm (h₁.trans hg)

theorem oriented_reduction (ht : 0 < t) (ht' : t ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i = 1) :
    ∃ l, Feasible l ∧ l.length ≤ Fintype.card I ∧ starScore D t w ≤ value t l := by
  let s := Finset.univ.filter fun i => 0 < w i
  have hs : Carries w s := by
    refine ⟨fun x hx => (Finset.mem_filter.mp hx).2,fun x hx => ?_⟩
    exact le_antisymm (le_of_not_gt fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (hw x)
  obtain ⟨l,hl,hn,hm',hv⟩ := reduction_step D t w ht ht' s hs
  exact ⟨l,⟨hl,hm'.trans hm⟩,hn.trans (Finset.card_le_univ s),hv⟩

/-- Any profile upper bound controls every nonedge discrepancy in the same budget. -/
theorem oriented_defect (ht : 0 < t) (ht' : t ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i = 1) {M : ℝ}
    (hM : ∀ l, Feasible l → l.length ≤ Fintype.card I → value t l ≤ M)
    {i j : I} (ha : Apart D i j) :
    starScore D t w + w i * w j * curvature D t w i j ≤ M := by
  have bound (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1) : starScore D t v ≤ M := by
    obtain ⟨l,hl,hn,hv⟩ := oriented_reduction D t v ht ht' hv hs
    exact hv.trans (hM l hl hn)
  have merge_bound (i j : I) : starScore D t (merge w i j) ≤ M := by
    apply bound _ _ ((merge_mass w i j).trans hm)
    intro x
    by_cases hx : x = j
    · subst x
      by_cases he : j = i
      · simpa [merge,shift,he] using hw i
      · simp [merge,shift,he]
    · simp only [merge,shift,ite_eq_right hx,sub_zero]
      split
      · exact add_nonneg (hw x) (hw j)
      · simpa only [add_zero] using hw x
  rcases (hw i).eq_or_lt with hi | hi
  · rw [← hi,zero_mul,zero_mul,add_zero]
    exact bound w hw hm
  rcases (hw j).eq_or_lt with hj | hj
  · rw [← hj,mul_zero,zero_mul,add_zero]
    exact bound w hw hm
  rcases merge_gain D t w ha hi hj with hg | hg
  · exact hg.trans (merge_bound i j)
  · exact hg.trans (merge_bound j i)

theorem oriented_twins (ht : 0 < t) (ht' : t ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hm : ∑ i, w i = 1)
    (hM : ∀ l, Feasible l → l.length ≤ Fintype.card I → value t l ≤ starScore D t w)
    {i j : I} (ha : Apart D i j) (hi : 0 < w i) (hj : 0 < w j) :
    ∀ x, 0 < w x → (D.arc x i ↔ D.arc x j) ∧ (D.arc i x ↔ D.arc j x) := by
  have hg := oriented_defect D t w ht ht' hw hm hM ha
  apply (curvature_zero D t w ht ha hw).mp
  have hn := curvature_nn D t w ht ha hw
  refine le_antisymm (le_of_not_gt ?_) hn
  intro hp
  exact (lt_add_of_pos_right _ (mul_pos (mul_pos hi hj) hp)).not_ge hg

theorem tournament_order (ht : t < 1) (hm : ∑ i, w i = 1)
    (hM : ∀ l, Feasible l → l.length ≤ Fintype.card I → value t l ≤ starScore D t w)
    {s : Finset I} (hc : Complete D s) (hw : Carries w s)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (ha : D.arc i j) : w i ≤ w j := by
  obtain ⟨l,hl,hn,hm',_,hv⟩ := tournament_profile D t w s hc hw.pos
  have h := hM l ⟨hl,hm'.trans ((supports_sum w hw).trans hm)⟩
    (hn.le.trans (Finset.card_le_univ s))
  rw [← hv,← tournament_cost D t w hc hw] at h
  have nn := inversion_nn D t w ht.le (carries_nn w hw)
  have h₁ : inversion D t w i j ≤ ∑ i ∈ s, ∑ j ∈ s, inversion D t w i j :=
    (Finset.single_le_sum (f := inversion D t w i) (fun j _ => nn i j) hj).trans
      (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => nn x y) hi)
  by_contra! h₀
  rw [inversion,ite_eq_left ha,max_eq_left (sub_nonneg.mpr h₀.le)] at h₁
  have h₂ := mul_pos (mul_pos (mul_pos (sub_pos.mpr ht) (hw.pos i hi)) (hw.pos j hj))
    (sub_pos.mpr h₀)
  linarith

def orderGraph (n : ℕ) : Digraph (Fin n) := ⟨(· < ·),fun h => lt_asymm h⟩

theorem get_totals (l : List ℝ) : (∑ i, l.get i) = l.sum ∧ (∑ i, l.get i ^ 2) = sq l := by
  induction l with
  | nil => simp [sq]
  | cons a l ih =>
    have h₀ (i : Fin l.length) : (a :: l).get i.succ = l.get i := by rfl
    simp only [List.length_cons,Fin.sum_univ_succ,List.get_cons_zero,h₀,List.sum_cons,sq,ih,and_self]

theorem order_pairs (l : List ℝ) :
    (∑ i, ∑ j, pairStar (orderGraph l.length) t l.get i j) = value t l := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    have h₀ (i : Fin l.length) : (a :: l).get i.succ = l.get i := by rfl
    have h₁ (i : Fin l.length) : 0 < i.succ := Nat.succ_pos _
    simp only [List.length_cons,Fin.sum_univ_succ,Finset.sum_add_distrib]
    simp only [pairStar,starKernel,apart_self,orderGraph,h₀,List.get_cons_zero,Fin.succ_lt_succ_iff,
      h₁,Fin.lt_irrefl,Fin.not_lt_zero,true_and,and_self,ite_true,ite_false,
      add_zero,zero_add,mul_zero,mul_one] at ih ⊢
    rw [ih,value]
    simp only [← Finset.mul_sum,← Finset.sum_mul,← pow_two,(get_totals l).1,(get_totals l).2]
    ring

/-- Every feasible profile is realized by the strict total order on its positions. -/
theorem oriented_realizes {l : List ℝ} (hl : Feasible l) :
    (∀ i, 0 < l.get i) ∧ (∑ i, l.get i) = 1 ∧
      starScore (orderGraph l.length) t l.get = value t l := by
  have h₀ (i : Fin l.length) := hl.1 _ (l.get_mem i)
  have hc : Complete (orderGraph l.length) Finset.univ :=
    fun _ _ _ _ h => lt_or_gt_of_ne h
  have hw : Carries l.get Finset.univ :=
    ⟨fun i _ => h₀ i,fun i hi => (hi (Finset.mem_univ _)).elim⟩
  exact ⟨h₀,(get_totals l).1.trans hl.2,(score_pairs _ t _ hc hw).trans (order_pairs t l)⟩

/-- Equality of the two optimization problems at every finite support budget. -/
theorem oriented_cap (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ) (M : ℝ) :
    (∀ l, Feasible l → l.length ≤ n → value t l ≤ M) ↔
    (∀ (J : Type) [Fintype J] (G : Digraph J) (v : J → ℝ),
      Fintype.card J ≤ n → (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 → starScore G t v ≤ M) := by
  constructor
  · intro h J _ G v hJ hv hm
    obtain ⟨l,hl,hn,hs⟩ := oriented_reduction G t v ht ht' hv hm
    exact hs.trans (h l hl (hn.trans hJ))
  · intro h l hl hn
    obtain ⟨hp,hm,hs⟩ := oriented_realizes t hl
    rw [← hs]
    exact h _ _ _ (by rwa [Fintype.card_fin]) (fun i => (hp i).le) hm

end Layer
