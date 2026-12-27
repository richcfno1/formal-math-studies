import Backward

/-! Every surviving face admits a schedule. At a high rebate the worst
loss hits that larger amount. At the next rank either the budget is tight
or both types already receive the baseline. -/

noncomputable section
namespace Rebate
open Finset

variable {n m s d k : ℕ} {t b : ℝ}

variable {f : ℕ} {z e w : ℝ} {r : Bids}

theorem flat (ht : 0 ≤ t) (hb : 0 ≤ b) : Stage n s (n*t+b) (s*t) (fun _ => t) k := by
  refine ⟨ht,ht,?_,fun _ hs => floor_paid hs k le_rfl le_rfl⟩
  unfold total; linarith

theorem high_stage (hk : k < s) (hs : s ≤ n) (hz : 0 ≤ z) (ht : z ≤ t)
    (hx : r k = t-z) (hy : r (k+1) = t+e) (he : 0 ≤ e)
    (hp : ((s:ℝ)-k)*e = k*z) (hb : ((n:ℝ)-s)*e ≤ b) :
    Stage n s (n*t+b) (s*t) r k := by
  have hsum : total n k (r k) (r (k+1)) = n*t + ((n:ℝ)-s)*e := by
    rw [hx,hy,total]; linarith
  refine ⟨by linarith,by linarith,hsum.trans_le (by linarith),fun S hd => ?_⟩
  have h := max_loss hd (hk.le.trans hs) (r k) (r (k+1)) (t+e) (by linarith) hy.le
  rw [hsum] at h
  exact le_trans (by linarith) h

theorem low_stage (hk : k+1 ≤ n) (ht : 0 ≤ t)
    (hx : r (k+1) = t+e) (hy : r (k+2) = t-w) (he : 0 ≤ e)
    (hb : ((n:ℝ)-s)*e ≤ b) (hw : 0 ≤ w) (hu : w ≤ t)
    (hc : (k+1)*e-b ≤ ((n:ℝ)-k-1)*w)
    (hv : w = 0 ∨ (k+1)*e-b = ((n:ℝ)-k-1)*w) :
    Stage n s (n*t+b) (s*t) r (k+1) := by
  refine ⟨by linarith,by change 0 ≤ r (k+2); linarith,?_,fun S hd => ?_⟩
  · change total n (k+1) (r (k+1)) (r (k+2)) ≤ _
    rw [hx,hy,total,Nat.cast_add,Nat.cast_one]
    linarith
  · rcases hv with h₀|h₀
    · exact floor_paid hd (k+1) (x := r (k+1)) (y := r (k+2))
        (by linarith) (by linarith)
    · have h := max_loss hd hk (r (k+1)) (r (k+2)) (t+e) hx.le (by linarith)
      have hsum : total n (k+1) (r (k+1)) (r (k+2)) = n*t+b := by
        rw [hx,hy,total,Nat.cast_add,Nat.cast_one]
        linarith
      rw [hsum] at h
      exact le_trans (by linarith) h

theorem same_stage {B T : ℝ} {q : Bids} (h : Stage n s B T r k)
    (he : q k = r k) (hf : q (k+1) = r (k+1)) : Stage n s B T q k := by
  refine ⟨he.trans_ge h.nn,hf.trans_ge h.next,by rw [he,hf]; exact h.budget,?_⟩
  intro S hs
  simpa only [blockAmount,he,hf] using h.kept S hs

theorem produce (hs : s ≤ n) (hf : s < k+f) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hg : Good n s k f t b z) :
    ∃ r, r k = t-z ∧ Schedule n s k (n*t+b) (s*t) r := by
  induction f generalizing k z with
  | zero =>
    have he := (terminal (show s ≤ k by omega)).mp hg
    exact ⟨fun _ => t,by linarith,fun _ _ _ => flat ht hb⟩
  | succ f ih =>
    by_cases hks : s ≤ k
    · have he := (terminal hks).mp hg
      exact ⟨fun _ => t,by linarith,fun _ _ _ => flat ht hb⟩
    have hk : k < s := by omega
    obtain ⟨e,w,he,hp,hb',hw,hw',hc,hv⟩ := pull hs hk ht hb hz hg
    obtain ⟨q,hq,hsq⟩ := ih (by omega) hw hw'
    let r : Bids := fun i => if i = k then t-z else if i = k+1 then t+e else q i
    have hx : r k = t-z := by simp [r]
    have hy : r (k+1) = t+e := by simp [r]
    have hr (j : ℕ) (hj : k+2 ≤ j) : r j = q j := by
      simp [r,show j ≠ k by omega,show j ≠ k+1 by omega]
    refine ⟨r,hx,fun j hj hn => ?_⟩
    rcases hj.eq_or_lt with rfl|hj'
    · exact high_stage hk hs hz (good_le ht hg) hx hy he hp hb'
    rcases (show k+1 ≤ j from hj').eq_or_lt with heq|heq
    · subst j
      exact low_stage hn ht hy ((hr _ le_rfl).trans hq) he hb' hw (good_le ht hw') hc hv
    · exact same_stage (hsq j heq hn) (hr _ heq) (hr _ (by omega))

theorem sufficient (hs : s ≤ n) (ht : 0 ≤ t) (hb : 0 ≤ 1-n*t)
    (hg : Good n s (m+1) (s+1) t (1-n*t) t) :
    ∃ r, Secure n m s 1 (s*t) (extend n r) := by
  obtain ⟨q,hq,hc⟩ := produce hs (by omega) ht hb ht hg
  rw [sub_self] at hq
  rw [add_sub_cancel] at hc
  let r : Bids := fun i => if i ≤ m+1 then 0 else q i
  have hr (j : ℕ) (hj : m+1 ≤ j) : r j = q j := by
    rcases hj.eq_or_lt with rfl|he
    · simp [r,hq]
    · simp [r,he.not_ge]
  exact ⟨r,extend_secure (fun _ hi => by simp [r,hi]) (fun j hj hn =>
    same_stage (hc _ hj hn) (hr _ hj) (hr _ (by omega)))⟩

end Rebate
