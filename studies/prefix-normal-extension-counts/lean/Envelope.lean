import Words

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def B (w : Word) (t : ℕ) := (good w t).sup wt
def Q (w : Word) (t : ℕ) := B w (w.length+t) - wt w

variable {w v x y : Word} {i j t m : ℕ}

theorem B_le {a : ℕ} (h : ∀ x : Word, x.length=t → Fits w x → wt x ≤ a) : B w t ≤ a :=
  Finset.sup_le (fun x hx => (mem_good.mp hx).elim (h x))
theorem Fits.le (hx : Fits w x) (h : x.length=t) : wt x ≤ B w t :=
  le_sup (f := wt) (mem_good.mpr ⟨h,hx⟩)
theorem Fits.bound (hx : Fits w x) (i : ℕ) : S x i ≤ B w i := by
  have e := (hx.take i).pad (i-x.length)
  have a := e.le (show (x.take i ++ zeros (i-x.length)).length = i by simp; omega)
  simpa [S] using a

theorem Fits.all (hx : Fits w x) (i t : ℕ) :
    S x (i+t) ≤ S x i + B w t := by
  rw [S_drop]
  exact Nat.add_le_add_left ((hx.drop i).bound t) _

theorem B_len (w : Word) (i : ℕ) : B w i ≤ i :=
  B_le fun x hl _ => (wt_le x).trans_eq hl
@[simp] theorem B_zero (w : Word) : B w 0 = 0 := Nat.eq_zero_of_le_zero (B_len _ _)
theorem B_mono (w : Word) (h : i ≤ j) : B w i ≤ B w j := by
  apply B_le
  intro x hl hx
  have a := (hx.pad (j-i)).le (show (x ++ zeros (j-i)).length = j by simp; omega)
  simpa using a
theorem B_sub (w : Word) (i t : ℕ) : B w (i+t) ≤ B w i + B w t := by
  apply B_le
  intro x hl hx
  have := hx.bound i
  have a := hx.all i t
  rw [S_sat hl.le] at a
  omega
theorem B_lip (w : Word) (h : i ≤ j) : B w j ≤ B w i + (j-i) := by
  have a := B_sub w i (j-i)
  rw [Nat.add_sub_of_le h] at a
  exact a.trans (Nat.add_le_add_left (B_len _ _) _)

theorem Normal.Beq (h : Normal w) (hi : i ≤ w.length) : B w i = S w i := by
  refine le_antisymm (B_le ?_) ((normal_iff.mp h).bound i)
  intro x hl hx
  have a := hx 0 i hi
  simpa [hl.symm] using a

theorem Normal.Bend (h : Normal w) : B w w.length = wt w := by
  rw [h.Beq le_rfl,S_end]
theorem Normal.BQ (h : Normal w) (i : ℕ) : B w (w.length+i) = wt w + Q w i := by
  have := B_mono w (Nat.le_add_right w.length i)
  unfold Q
  rw [h.Bend] at this
  omega

theorem realize {f : ℕ → ℕ} (z : f 0 = 0)
    (step : ∀ i, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + 1) (m : ℕ) :
    ∃ x : Word, x.length=m ∧ ∀ i, i ≤ m → S x i = f i := by
  induction m with
  | zero =>
    refine ⟨[],rfl,?_⟩
    intro i hi
    simp [Nat.eq_zero_of_le_zero hi,z]
  | succ m ih =>
    obtain ⟨x,hl,hx⟩ := ih
    refine ⟨x++[decide (f m < f (m+1))],by simp [hl],?_⟩
    intro i hi
    by_cases ht : i ≤ m
    · rw [S_left _ (by omega), hx i ht]
    obtain rfl : i = m+1 := by omega
    have a := hx m le_rfl
    rw [S_sat hl.le] at a
    rw [S_sat (by simp [hl]),wt_app,a]
    have := step m
    by_cases h : f m < f (m+1)
    · simp [h,wt]
      omega
    simp [h,wt]
    omega

theorem Normal.greedy (_h : Normal w) (m : ℕ) :
    ∃ x : Word, x.length=m ∧ (∀ i, i ≤ m → S x i = B w i) ∧ Normal x := by
  obtain ⟨x,hl,hx⟩ := realize (B_zero w) (fun i =>
    ⟨B_mono _ (by omega),B_sub w i 1 |>.trans (Nat.add_le_add_left (B_len _ _) _)⟩) m
  refine ⟨x,hl,hx,normal_iff.mpr (fits_check ?_)⟩
  intro i t hi _
  rw [hx _ (by omega),hx _ (by omega),hx _ (by omega)]
  exact B_sub w i t

theorem Normal.suffix (h : Normal w) (m : ℕ) :
    ∃ x : Word, x.length=m ∧ Normal (w++x) ∧ ∀ i, i ≤ m → S x i = Q w i := by
  obtain ⟨v,hl,hv,hp⟩ := h.greedy (w.length+m)
  have a : v.take w.length = w := by
    refine eq_word (by simp [hl]) ?_
    intro i hi
    simp only [List.length_take] at hi
    rw [S_take,min_eq_left (by omega),hv i (by omega),h.Beq (by omega)]
  have b : w ++ v.drop w.length = v := by
    simpa only [a] using List.take_append_drop w.length v
  refine ⟨v.drop w.length, by simp [hl], b.symm ▸ hp, ?_⟩
  intro i hi
  have l := hv (w.length+i) (by omega)
  rw [← b] at l
  rw [S_after, h.BQ] at l
  omega

theorem Normal.Qbound (h : Normal w) (hx : Normal (w++x)) (i : ℕ) : S x i ≤ Q w i := by
  have a := hx.fits.bound (w.length+i)
  rw [S_after,h.BQ] at a
  omega

theorem Normal.Qzero (h : Normal w) : Q w 0 = 0 := by simp [Q,h.Bend]
theorem Q_mono (w : Word) (h : i ≤ j) : Q w i ≤ Q w j :=
  Nat.sub_le_sub_right (B_mono _ (Nat.add_le_add_left h _)) _
theorem Normal.Qsub (h : Normal w) (i j : ℕ) : Q w (i+j) ≤ Q w i + B w j := by
  have a := B_sub w (w.length+i) j
  rw [Nat.add_assoc,h.BQ,h.BQ] at a
  omega
theorem fits_one (s : Starts w) : Fits w [true] := by
  intro i t ht
  rcases t with _|t
  · simp
  have a := S_mono w (show 1 ≤ t+1 by omega)
  rw [s.one] at a
  have b := S_le [true] (i+(t+1))
  change _ ≤ 1 at b
  omega

theorem Normal.large (h : Normal w) (s : Starts w) (r : ℕ) : ∃ i, r ≤ Q w i := by
  induction r with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨x,hl,hx,_⟩ := h.greedy (w.length+i)
    have hfit : Fits w x := by
      apply fits_check
      intro a b ha hb
      rw [hx _ (by omega),hx _ (by omega),← h.Beq hb]
      exact B_sub _ _ _
    have l := (hfit.sep (fits_one s) le_rfl).le
      (show (x++(zeros w.length ++ [true])).length = w.length+(i+w.length+1) by simp; omega)
    have b := hx (w.length+i) le_rfl
    rw [S_sat hl.le,h.BQ] at b
    rw [wt_app,wt_app,wt_zeros,show wt [true] = 1 from rfl,h.BQ] at l
    exact ⟨i+w.length+1,by omega⟩

end
end Prefix
