import Envelope

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {w v x y : Word} {i j t m r : ℕ}

def Cross (w x : Word) : Prop := ∀ i j, w.length+i+j ≤ x.length →
  S x (w.length+i+j) ≤ wt w + S x i + S x j

theorem Normal.cross (h : Normal (w++x)) : Cross w x := by
  intro i j _
  have a := h.sub (w.length+i) (w.length+j)
  rw [show w.length+i+(w.length+j)=w.length+(w.length+i+j) by omega,
    S_after,S_after,S_after] at a
  omega

theorem Normal.criterion (h : Normal w)
    (hq : ∀ i, i ≤ x.length → S x i ≤ Q w i) (hf : Fits w x)
    (hc : Cross w x) : Normal (w++x) := by
  have b : ∀ i, i ≤ (w++x).length → S (w++x) i ≤ B w i := by
    intro i hi
    by_cases ht : i ≤ w.length
    · rw [S_left _ ht,h.Beq ht]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge ht)
    rw [S_after,h.BQ]
    simp only [List.length_append] at hi
    exact Nat.add_le_add_left (hq j (by omega)) _
  have c : ∀ i j, i+j ≤ (w++x).length → i ≤ w.length →
      S (w++x) (i+j) ≤ S (w++x) i + S (w++x) j := by
    intro i j hij hi
    by_cases hj : j ≤ w.length
    · rw [S_left _ hi,S_left _ hj,← h.Beq hi,← h.Beq hj]
      exact (b _ hij).trans (B_sub _ i j)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hj)
    rw [show i+(w.length+k)=w.length+(k+i) by omega,S_after,S_left _ hi,S_after]
    have := hf k i hi
    omega
  apply normal_iff.mpr
  apply fits_check
  intro i j hij _
  by_cases hi : i ≤ w.length
  · exact c i j hij hi
  by_cases hj : j ≤ w.length
  · rw [Nat.add_comm i j,Nat.add_comm (S _ i)]
    exact c _ _ (by omega) hj
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hi)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hj)
  rw [show w.length+a+(w.length+u) = w.length+(w.length+a+u) by omega,S_after,S_after,S_after]
  simp only [List.length_append] at hij
  have := hc a u (by omega)
  omega

theorem cross_light (hx : wt x ≤ wt w) : Cross w x := by
  intro i j _
  have := S_le x (w.length+i+j)
  omega

theorem Normal.weight (h : Normal w) (hx : Normal (w++x)) : wt x ≤ Q w x.length := by
  simpa using h.Qbound hx x.length

theorem Same.symm (g : Same w v) : Same v w := fun m hm => (g m hm).symm

theorem Same.force (g : Same w v) (hm : 0 < m)
    (inc : ∀ y, y.length=m → Normal (w++y) → Normal (v++y))
    (hl : x.length=m) (hx : Normal (v++x)) : Normal (w++x) := by
  have ss : exts w m ⊆ exts v m := by
    intro y hy
    obtain ⟨l,p⟩ := mem_exts.mp hy
    exact mem_exts.mpr ⟨l,inc _ l p⟩
  have eq := eq_of_subset_of_card_le ss (g m hm).ge
  have : x ∈ exts w m := eq.symm ▸ mem_exts.mpr ⟨hl,hx⟩
  exact (mem_exts.mp this).2

theorem Fits.change (h : Fits w x) (hk : wt x ≤ r)
    (hle : ∀ i, min r (S w i) ≤ S v i) (_hr : r ≤ wt v)
    (hw : r ≤ wt w) : Fits v x := by
  intro i t _
  have s := hle t
  have u := S_le x (i+t)
  by_cases ht : t ≤ w.length
  · have := h i t ht
    omega
  rw [S_sat (show w.length ≤ t by omega)] at s
  omega

theorem Same.step (g : Same w v) (h : Normal w) (k : Normal v)
    (hw : r ≤ wt w) (hv : r ≤ wt v) (hle : ∀ i, min r (S w i) ≤ S v i)
    (hprev : ∀ i, i < m → Q w i = Q v i)
    (hm : Q w m ≤ r) : Q v m ≤ Q w m := by
  by_contra! e
  have mp : 0 < m := by
    by_contra! ml
    rw [Nat.eq_zero_of_le_zero ml,h.Qzero,k.Qzero] at e
    omega
  obtain ⟨x,xl,xn,xq⟩ := k.suffix m
  have a : Normal (w++x) := by
    refine g.force mp ?_ xl xn
    intro y yl yn
    have b := h.weight yn
    rw [yl] at b
    refine k.criterion ?_ (yn.tail.change (b.trans hm) hle hv hw)
      (cross_light (by omega))
    intro i hi
    by_cases u : i < m
    · rw [← hprev i u]
      exact h.Qbound yn i
    obtain rfl : i=m := by omega
    exact (h.Qbound yn _).trans e.le
  have b := h.Qbound a m
  rw [xq m le_rfl] at b
  omega

theorem Same.initial (g : Same w v) (h : Normal w) (k : Normal v)
    (hw : r ≤ wt w) (hv : r ≤ wt v)
    (he : ∀ i, min r (S w i) = min r (S v i))
    (hm : Q w m ≤ r ∨ Q v m ≤ r) : Q w m = Q v m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have prev : ∀ i, i<m → Q w i = Q v i := by
      intro i hi
      have := Q_mono w hi.le
      have := Q_mono v hi.le
      exact ih i hi (by omega)
    have a := g.step h k hw hv (fun i => (he i).trans_le (min_le_right _ _)) prev
    have b := g.symm.step k h hv hw (fun i => (he i).symm.trans_le (min_le_right _ _))
      (fun i hi => (prev i hi).symm)
    omega

@[simp] theorem wt_reverse (x : Word) : wt x.reverse = wt x := List.count_reverse
theorem S_reverse (x : Word) (i : ℕ) : S x.reverse i + S x (x.length-i) = wt x := by
  rw [S,List.take_reverse,wt_reverse,add_comm]
  unfold S
  rw [← wt_app,List.take_append_drop]

theorem Fits.rev (hx : Fits w x) : Fits w x.reverse := by
  intro i t ht
  have a := S_reverse x i
  have b := S_reverse x (i+t)
  have c := hx (x.length-(i+t)) t ht
  have d := S_mono x (show x.length-i ≤ x.length-(i+t)+t by omega)
  omega

def packed (w : Word) (m t : ℕ) : Word := zeros (m-t) ++ (w.take t).reverse
theorem packed_len (ht : t ≤ w.length) (hm : t ≤ m) : (packed w m t).length=m := by
  simp [packed]
  omega
theorem packed_blank (w : Word) (m t : ℕ) : S (packed w m t) (m-t) = 0 := by
  simp [packed,S_app]
theorem packed_count (w : Word) (m t : ℕ) : wt (packed w m t) = S w t := by
  simp [packed,S]

theorem Normal.pack (h : Normal w) (ht : t ≤ w.length) (hm : t ≤ m)
    (hq : S w t ≤ Q w m) : Normal (w ++ packed w m t) := by
  have hf := ((normal_iff.mp h).take t).rev.front (m-t)
  have a : wt (packed w m t) ≤ wt w := by rw [packed_count]; exact S_le _ _
  refine h.criterion ?_ hf (cross_light a)
  intro i hi
  rw [packed_len ht hm] at hi
  rw [packed,S_app,S_zeros,zero_add,zeros_len]
  by_cases l : i ≤ m-t
  · simp [Nat.sub_eq_zero_of_le l]
  have s := h.Qsub i (m-i)
  rw [Nat.add_sub_of_le hi,h.Beq (by omega)] at s
  have b := S_reverse (w.take t) (i-(m-t))
  rw [List.length_take,min_eq_left ht,show t-(i-(m-t))=m-i by omega,S_take,
      min_eq_left (by omega)] at b
  change _ = S w t at b
  omega

theorem Same.threshold (g : Same w v) (h : Normal w) (k : Normal v) (s : Starts w)
    (hw : r ≤ wt w) (hv : r ≤ wt v)
    (he : ∀ i, min r (S w i) = min r (S v i)) :
    ∃ m, 0<m ∧ Q w m=r+1 ∧ (∀ i, i<m → Q w i≤r) ∧
      ∀ i, i≤m → Q w i=Q v i := by
  have a := h.large s (r+1)
  let m := Nat.find a
  have b : r+1 ≤ Q w m := Nat.find_spec a
  have p : 0<m := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,h.Qzero] at b
    omega
  have e : ∀ i, i<m → Q w i≤r := by
    intro i hi
    have := Nat.find_min a hi
    omega
  have u : ∀ i, i<m → Q w i=Q v i :=
    fun i hi => g.initial h k hw hv he (.inl (e i hi))
  have l := e (m-1) (by omega)
  have d := u (m-1) (by omega)
  have f := h.Qsub (m-1) 1
  have z := k.Qsub (m-1) 1
  rw [show m-1+1=m by omega] at f z
  have := B_len w 1
  have := B_len v 1
  refine ⟨m,p,by omega,e,?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl | hi
  · by_cases q : Q v m ≤ r
    · exact g.initial h k hw hv he (.inr q)
    omega
  exact u i hi

theorem Same.no_diverge (g : Same w v) (h : Normal w) (k : Normal v) (s : Starts w)
    (hw : t ≤ w.length) (hv : t ≤ v.length)
    (he : ∀ i, i<t → S w i = S v i) (hd : S w t < S v t) : False := by
  let r := S w t
  have hw' : r ≤ wt w := S_le _ _
  have hv' : r+1 ≤ wt v := hd.trans_le (S_le _ _)
  have hcap : ∀ i, min r (S w i) = min r (S v i) := by
    intro i
    rcases lt_or_ge i t with a|a
    · rw [he i a]
    have := S_mono w a
    have := S_mono v a
    unfold r
    omega
  obtain ⟨m,mp,mq,_,m2⟩ := g.threshold h k s hw' (by omega) hcap
  have q : Q v m = r+1 := (m2 _ le_rfl).symm.trans mq
  have l : t ≤ m := by
    by_contra! e
    have a := k.Qsub 0 m
    rw [k.Qzero,zero_add,zero_add,k.Beq (by omega),← he m e] at a
    have := S_mono w e.le
    unfold r at q
    omega
  have t1 : S v t = r+1 := by
    have u : 0<t := by
      by_contra! b
      rw [Nat.eq_zero_of_le_zero b,S_zero,S_zero] at hd
      omega
    have a := S_lip v (show t-1≤t by omega)
    rw [← he (t-1) (by omega)] at a
    have := S_mono w (show t-1≤t by omega)
    unfold r
    omega
  have hl := packed_len hv l
  have pn : Normal (w++packed v m t) := by
    refine g.force mp ?_ hl (k.pack hv l (t1.trans_le q.ge))
    intro y yl yn
    have a := h.weight yn
    rw [yl,mq] at a
    refine k.criterion ?_ ?_ (cross_light (by omega))
    · intro i hi
      rw [← m2 i (by omega)]
      exact h.Qbound yn _
    intro i j _
    rcases lt_or_ge j t with b|b
    · rw [← he j b]
      exact yn.tail i j (by omega)
    have := S_mono v b
    have := S_le y (i+j)
    omega
  have a := pn.tail (m-t) t hw
  rw [packed_blank,S_sat (by omega),packed_count] at a
  omega

theorem Same.prefix (g : Same w v) (h : Normal w) (k : Normal v)
    (s : Starts w) (u : Starts v) (hw : t≤w.length) (hv : t≤v.length) :
    S w t = S v t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have prev : ∀ i, i<t → S w i = S v i := fun i hi => ih i hi (by omega) (by omega)
    exact le_antisymm (le_of_not_gt (g.symm.no_diverge k h u hv hw
      (fun i hi => (prev i hi).symm))) (le_of_not_gt (g.no_diverge h k s hw hv prev))

end
end Prefix
