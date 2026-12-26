import Transport

/-! One shared margin enters both switcher tables. At a fixed interior mass
the stayer tails can be made simultaneously optimal at every cut. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


def early (p : Marg n) (x : ℝ) : Marg n :=
  fun i => min (pre p (i.val+1)) x - min (pre p i) x

def late (p : Marg n) (x : ℝ) : Marg n := p - early p (total p-x)

def Part (p v : Marg n) : Prop := ∀ i, 0 ≤ v i ∧ v i ≤ p i

variable {p v : Marg n} {x y s : ℝ} {k m : ℕ}

theorem Part.nn (h : Part p v) : ∀ i, 0 ≤ v i := fun i => (h i).1
theorem Part.le (h : Part p v) : ∀ i, v i ≤ p i := fun i => (h i).2
theorem Part.rem (h : Part p v) : ∀ i, 0 ≤ (p-v) i :=
  fun i => sub_nonneg.mpr (h.le i)

theorem pre_add (p q : Marg n) (k : ℕ) : pre (p+q) k = pre p k + pre q k := by
  rw [pre, pre, pre, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; split <;> simp

theorem total_add (p q : Marg n) : total (p+q) = total p + total q := by
  simp [total, sum_add_distrib]

theorem post_add (p q : Marg n) (k : ℕ) : post (p+q) k = post p k + post q k := by
  rw [post, total_add, pre_add, post, post]; ring

theorem early_pre (p : Marg n) (h0 : 0 ≤ x) (hk : k ≤ n+1) :
    pre (early p x) k = min (pre p k) x := by
  unfold early
  rw [telescope (fun j => min (pre p j) x) hk, pre_zero, min_eq_left h0, sub_zero]

theorem early_total (p : Marg n) (h0 : 0 ≤ x) (hx : x ≤ total p) :
    total (early p x) = x := by
  rw [← pre_full, early_pre p h0 le_rfl, pre_full, min_eq_right hx]

theorem early_mono (hp : ∀ i, 0 ≤ p i) (h : x ≤ y) (i : Level n) :
    early p x i ≤ early p y i :=
  sub_nonneg.mp (block_nn (pre_mono hp (Nat.le_succ _)) h)

theorem early_part (hp : ∀ i, 0 ≤ p i) (hx : x ≤ total p) : Part p (early p x) := by
  refine fun i => ⟨sub_nonneg.mpr (min_le_min_right _ (pre_mono hp (Nat.le_succ _))),
    (early_mono hp hx i).trans_eq ?_⟩
  rw [early, min_eq_left (pre_le hp _), min_eq_left (pre_le hp _), pre_step]
  ring

theorem late_total (p : Marg n) (h0 : 0 ≤ x) (hx : x ≤ total p) :
    total (late p x) = x := by
  rw [late, total_sub, early_total p (sub_nonneg.mpr hx) (sub_le_self _ h0)]
  ring

theorem late_part (hp : ∀ i, 0 ≤ p i) (h0 : 0 ≤ x) : Part p (late p x) := by
  have h := early_part hp (sub_le_self (total p) h0)
  exact fun i => ⟨h.rem i, sub_le_self _ (h.nn i)⟩

theorem late_pre (p : Marg n) (hx : x ≤ total p) (hk : k ≤ n+1) :
    pre (late p x) k = max 0 (x - post p k) := by
  rw [late, pre_sub, early_pre _ (sub_nonneg.mpr hx) hk, post]
  rcases le_total (pre p k) (total p-x) with h|h
  · rw [min_eq_left h, max_eq_left (by linarith), sub_self]
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem early_post (p : Marg n) (h0 : 0 ≤ x) (hx : x ≤ total p) (hk : k ≤ n+1) :
    post (early p x) k = max 0 (x - pre p k) := by
  rw [post, early_total p h0 hx, early_pre _ h0 hk]
  rcases le_total (pre p k) x with h|h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith), sub_self]

theorem lower_pre (hv : Part p v) (hk : k ≤ m) :
    max 0 (pre v m - pre p m + pre p k) ≤ pre v k := by
  have h := pre_mono hv.rem hk
  rw [pre_sub, pre_sub] at h
  exact max_le (pre_nn hv.nn k) (by linarith)

theorem lower_post (hv : Part p v) (hk : m ≤ k) :
    max 0 (post v m - post p m + post p k) ≤ post v k := by
  have h := pre_mono hv.rem hk
  rw [pre_sub, pre_sub] at h
  simp only [post]
  exact max_le (sub_nonneg.mpr (pre_le hv.nn _)) (by linarith)

theorem attain_pre (hp : ∀ i, 0 ≤ p i) (hm : m ≤ n+1)
    (h0 : 0 ≤ x) (hx : x ≤ pre p m) (hr : 0 ≤ s-x) (he : s-x ≤ post p m) :
    ∃ v, Part p v ∧ total v = s ∧ pre v m = x ∧ ∀ k ≤ m,
      pre v k = max 0 (x - pre p m + pre p k) := by
  let a := early p (pre p m)
  have ha := early_part hp (pre_le hp m)
  have ht : total a = pre p m := early_total p (pre_nn hp _) (pre_le hp _)
  have hx' : x ≤ total a := hx.trans_eq ht.symm
  have he' : s-x ≤ total p := he.trans (sub_le_self _ (pre_nn hp _))
  let v := late a x + late p (s-x)
  have hv : Part p v := by
    have h₁ := late_part ha.nn h0
    have h₂ := late_part hp hr
    refine fun i => ⟨add_nonneg (h₁.nn i) (h₂.nn i), ?_⟩
    have hc := early_mono hp (show pre p m ≤ total p-(s-x) by unfold post at he; linarith) i
    refine (add_le_add (h₁.le i) (le_refl (late p (s-x) i))).trans ?_
    simp only [late, Pi.sub_apply]; linarith
  have hf : ∀ k ≤ m, pre v k = max 0 (x - pre p m + pre p k) := by
    intro k hk
    have hk' := hk.trans hm
    have ha' : pre a k = pre p k := by
      unfold a; rw [early_pre p (pre_nn hp _) hk', min_eq_left (pre_mono hp hk)]
    have h : s-x ≤ post p k := he.trans (sub_le_sub le_rfl (pre_mono hp hk))
    unfold v; rw [pre_add, late_pre a hx' hk', late_pre p he' hk',
      max_eq_left (sub_nonpos.mpr h), add_zero, post, ht, ha']
    congr 1; ring
  refine ⟨v,hv,?_,?_,hf⟩
  · unfold v; rw [total_add, late_total a h0 hx', late_total p hr he']; ring
  · rw [hf m le_rfl, sub_add_cancel, max_eq_right h0]

theorem attain_post (hp : ∀ i, 0 ≤ p i) (hm : m ≤ n+1)
    (h0 : 0 ≤ x) (hx : x ≤ post p m) (hr : 0 ≤ s-x) (he : s-x ≤ pre p m) :
    ∃ v, Part p v ∧ total v = s ∧ post v m = x ∧ ∀ k, m ≤ k → k ≤ n+1 →
      post v k = max 0 (x - post p m + post p k) := by
  let a := p - early p (pre p m)
  have ha : ∀ i, 0 ≤ a i := (early_part hp (pre_le hp m)).rem
  have ht : total a = post p m := by
    unfold a; rw [total_sub, early_total p (pre_nn hp _) (pre_le hp _)]; rfl
  have hx' : x ≤ total a := hx.trans_eq ht.symm
  have he' : s-x ≤ total p := he.trans (pre_le hp _)
  let v := early a x + early p (s-x)
  have hv : Part p v := by
    have h₁ := early_part ha hx'
    have h₂ := early_part hp he'
    refine fun i => ⟨add_nonneg (h₁.nn i) (h₂.nn i), ?_⟩
    refine (add_le_add (h₁.le i) (early_mono hp he i)).trans_eq ?_
    exact sub_add_cancel _ _
  have hf : ∀ k, m ≤ k → k ≤ n+1 → post v k = max 0 (x - post p m + post p k) := by
    intro k hk hk'
    have ha' : pre a k = pre p k - pre p m := by
      unfold a
      rw [pre_sub, early_pre p (pre_nn hp _) hk', min_eq_right (pre_mono hp hk)]
    unfold v
    rw [post_add, early_post a h0 hx' hk', early_post p hr he' hk',
      max_eq_left (sub_nonpos.mpr (he.trans (pre_mono hp hk))), add_zero, ha', post, post]
    congr 1; ring
  refine ⟨v,hv,?_,?_,hf⟩
  · unfold v; rw [total_add, early_total a h0 hx', early_total p hr he']; ring
  · rw [hf m le_rfl hm, sub_add_cancel, max_eq_right h0]

end IV
