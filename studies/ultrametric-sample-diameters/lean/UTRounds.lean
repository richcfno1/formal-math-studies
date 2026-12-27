import UTUpper

/-! # Pairing rounds with a possible leftover block -/

namespace TreeD
open Finset
variable {a m r n : ℕ} {s : Stock} {T U : Schedule}

def Builds (a n : ℕ) (T : Schedule) :=
  T.length + 1 = n ∧ legal (stack a n) T ∧ endStock (stack a n) T = stack (a*n) 1 ∧
  ∀ p ∈ T, p.1+p.2 ≤ a*n

theorem concatenate (h : legal s T) (h' : legal (endStock s T) U) :
    legal s (T++U) ∧ endStock s (T++U) = endStock (endStock s T) U ∧
    weight s (T++U) = weight s T * weight (endStock s T) U := by
  induction T generalizing s with
  | nil => simpa [endStock,weight]
  | cons p T ih =>
    rw [legal] at h
    obtain ⟨hl,hf,hw⟩ := ih h.2 h'
    exact ⟨⟨h.1,hl⟩,hf,by rw [List.cons_append,weight,weight,hw,mul_assoc,endStock]⟩

theorem extra (h : legal s T) (v : Stock) :
    legal (s+v) T ∧ endStock (s+v) T = endStock s T + v ∧ weight s T ≤ weight (s+v) T := by
  induction T generalizing s with
  | nil => exact ⟨trivial,rfl,le_rfl⟩
  | cons p T ih =>
    rw [legal] at h
    have hp : Ready (s+v) p := ⟨h.1.1,h.1.2.1.trans (Nat.le_add_right _ _),
      h.1.2.2.trans (Nat.le_add_right _ _)⟩
    have he : step (s+v) p = step s p + v := by
      funext z
      have hl := step_balance hp z
      have hr := step_balance h.1 z
      simp only [Pi.add_apply] at hl ⊢
      omega
    obtain ⟨hg,hf,hw⟩ := ih h.2
    rw [legal,endStock,endStock,weight,weight,he]
    exact ⟨⟨hp,hg⟩,hf,Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.choose_le_choose _ (Nat.le_add_right _ _))
      (Nat.choose_le_choose _ (Nat.le_add_right _ _))) hw⟩

def batches (a m : ℕ) : Schedule := List.replicate m (a,a)

theorem batch_sizes (a m : ℕ) (p : Merge) (hp : p ∈ batches a m) : p.1+p.2 = a+a := by
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hp
  rfl

theorem batch_round (ha : 0 < a) (hr : r ≤ 1) (m : ℕ) :
    legal (stack a (2*m+r)) (batches a m) ∧
    endStock (stack a (2*m+r)) (batches a m) = stack (a+a) m + stack a r ∧
    (1 < a → (2*m+r).factorial ≤ weight (stack a (2*m+r)) (batches a m) * 2^m) := by
  induction m with
  | zero =>
    refine ⟨trivial,?_,?_⟩
    · funext z
      change stack a (2*0+r) z = _
      simp [stack]
    intro _
    change (2*0+r).factorial ≤ 1 * 2^0
    rw [mul_zero,zero_add]
    exact (Nat.factorial_le hr).trans (by decide)
  | succ m ih =>
    let s := stack a (2*m.succ+r)
    have hp : Ready s (a,a) := by
      refine ⟨⟨ha,le_rfl⟩,?_,by simp [takeB]⟩
      simp [s,takeA,stack]
      split_ifs <;> omega
    have he : step s (a,a) = stack a (2*m+r) + stack (a+a) 1 := by
      funext z
      simp only [s,step,takeA,stack,Pi.add_apply]
      split_ifs <;> omega
    obtain ⟨hl,hf,hw⟩ := extra ih.1 (stack (a+a) 1)
    rw [ih.2.1] at hf
    have hb : batches a (m+1) = (a,a)::batches a m := List.replicate_succ
    change legal s _ ∧ endStock s _ = _ ∧ (1 < a → _ ≤ weight s _ * _)
    rw [hb,legal,endStock,weight,he]
    refine ⟨⟨hp,hl⟩,hf.trans ?_,?_⟩
    · funext z
      simp only [Pi.add_apply,stack]
      split_ifs <;> omega
    intro ha'
    have hfactor : factor s (a,a) = (2*m.succ+r).choose 2 := by
      simp [factor,takeA,takeB,s,stack,ha',ha'.ne']
    have hx := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ 2*m.succ+r by omega)
    rw [show 2*m.succ+r-2 = 2*m+r by omega,show Nat.factorial 2 = 2 from rfl] at hx
    rw [hfactor,pow_succ,← hx]
    apply le_trans (Nat.mul_le_mul_left _ ((ih.2.2 ha').trans (Nat.mul_le_mul_right _ hw)))
    exact le_of_eq (by ring)

def finish (a m r : ℕ) : Schedule := if r = 0 then [] else [(a,(a+a)*m)]

theorem last_step (ha : 0 < a) (hm : 0 < m) (hr : r ≤ 1) :
    let s := stack ((a+a)*m) 1 + stack a r
    legal s (finish a m r) ∧ endStock s (finish a m r) = stack (a*(2*m+r)) 1 ∧
    (finish a m r).length = r ∧ ∀ p ∈ finish a m r, p.1+p.2 ≤ a*(2*m+r) := by
  have hbig : a < (a+a)*m := lt_of_lt_of_le (by omega : a < a+a) (Nat.le_mul_of_pos_right _ hm)
  have e : a*(2*m+r) = (a+a)*m + a*r := by ring
  rcases show r=0 ∨ r=1 by omega with rfl|rfl
  · refine ⟨trivial,?_,rfl,by simp [finish]⟩
    funext z
    simp [finish,endStock,stack,show a * (2*m) = (a+a)*m by ring]
  let p := (a,(a+a)*m)
  let s := stack ((a+a)*m) 1 + stack a 1
  have hp : Ready s p := by
    refine ⟨⟨ha,hbig.le⟩,?_,?_⟩
    · simp [p,takeA,s,stack,hbig.ne]
      split_ifs <;> omega
    · simp [p,takeB,s,stack,hbig.ne,hbig.ne',show (a+a)*m ≠ 1 by omega,show 1 < (a+a)*m by omega]
  refine ⟨⟨hp,trivial⟩,?_,rfl,?_⟩
  · change step s p = _
    funext z
    simp only [step,s,p,stack,takeA,takeB,Pi.add_apply,e,mul_one]
    split_ifs <;> omega
  · intro p hp
    simp [finish] at hp
    subst p
    rw [e]
    simp [add_comm]

theorem combine (ha : 0 < a) (hm : 0 < m) (hr : r ≤ 1) (h : Builds (a+a) m U) :
    ∃ T, Builds a (2*m+r) T ∧
      weight (stack (a+a) m) U ≤ weight (stack a (2*m+r)) T ∧
      (1 < a → (2*m+r).factorial * weight (stack (a+a) m) U ≤
        weight (stack a (2*m+r)) T * 2^m) := by
  obtain ⟨hu,hg,hf,hs⟩ := h
  obtain ⟨h1,h2,h3⟩ := batch_round ha hr m
  obtain ⟨hl,he,hw⟩ := extra hg (stack a r)
  rw [hf] at he
  obtain ⟨hl',he',hw'⟩ := concatenate (U := U) h1 (by rw [h2];exact hl)
  rw [h2,he] at he'
  rw [h2] at hw'
  obtain ⟨ht,ht',hlen,hsize⟩ := last_step ha hm hr
  obtain ⟨ha',he'',hw''⟩ := concatenate (U := finish a m r) hl' (by rw [he'];exact ht)
  rw [he',ht'] at he''
  rw [he',hw'] at hw''
  refine ⟨_,⟨?_,ha',he'',?_⟩,?_,?_⟩
  · rw [List.length_append,List.length_append,hlen,show (batches a m).length = m from
      List.length_replicate]
    omega
  · intro p hp
    have hb : (a+a)*m ≤ a*(2*m+r) := by nlinarith
    rcases List.mem_append.mp hp with h|h
    · rcases List.mem_append.mp h with b|u
      · exact (batch_sizes _ _ _ b).le.trans ((Nat.le_mul_of_pos_right _ hm).trans hb)
      · exact (hs p u).trans hb
    exact hsize _ h
  · rw [hw'']
    exact (hw.trans (Nat.le_mul_of_pos_left _ (positive h1))).trans
      (Nat.le_mul_of_pos_right _ (positive ht))
  · intro h
    rw [hw'']
    refine le_trans (Nat.mul_le_mul (h3 h) hw) ?_
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (positive ht)))
    exact le_of_eq (by ring)

end TreeD
