import Frontier

/-! One deterministic job and a queue with an arbitrary duration multiset.
Every list entry is the duration of a queued job minus that of the singleton. -/
noncomputable section
open Finset
open scoped Classical
namespace Queue

def rise (x : List ℝ) := (x.map fun t => max t 0).sum
def loss (x : List ℝ) := (x.map fun t => max (-t) 0).sum

def early (x : List ℝ) := x.filter fun t => decide (t < 0)
def late (x : List ℝ) := x.filter fun t => !(decide (t < 0))

def score (x : List ℝ) (k : ℕ) := (x.take k).sum

/-- Inserting the singleton after k pulls changes only its cross-pair costs. -/
def insertCost (b : ℝ) (x : List ℝ) (k : ℕ) :=
  ((x.take k).map fun t => b + t).sum + (x.drop k).length * b

theorem insert_score (b : ℝ) (x : List ℝ) (k : ℕ) :
    insertCost b x k = x.length * b + score x k := by
  have aux (u : List ℝ) : (u.map fun t => b + t).sum = u.length * b + u.sum := by
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ]
      ring
  have he : (x.take k).length + (x.drop k).length = x.length := by simp; omega
  unfold insertCost score
  rw [aux,← he,Nat.cast_add]
  ring

variable {x y u v : List ℝ} {r : ℝ} {k j : ℕ}

theorem mass_sum (x : List ℝ) : x.sum = rise x - loss x := by
  induction x with
  | nil => simp [rise,loss]
  | cons a x ih =>
    simp only [List.sum_cons,rise,loss,List.map_cons] at ih ⊢
    rcases le_total 0 a with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),ih]
      ring
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),ih]
    ring

theorem portions (x : List ℝ) :
    (early x ++ late x).Perm x ∧ (early x).sum = -loss x ∧ (late x).sum = rise x ∧
      (∀ a ∈ early x, a ≤ 0) ∧ (∀ a ∈ late x, 0 ≤ a) := by
  refine ⟨List.filter_append_perm _ _,?_,?_,?_,?_⟩
  · induction x with
    | nil => simp [early,loss]
    | cons a x ih =>
      unfold early loss at ih ⊢
      rcases lt_or_ge a 0 with h|h
      · simp [h,max_eq_left (neg_nonneg.mpr h.le),ih,add_comm]
      simp [h.not_gt,max_eq_right (neg_nonpos.mpr h),ih]
  · induction x with
    | nil => simp [late,rise]
    | cons a x ih =>
      unfold late rise at ih ⊢
      rcases lt_or_ge a 0 with h|h
      · simp [h,max_eq_right h.le,ih]
      simp [h.not_gt,max_eq_left h,ih]
  · exact fun a ha => (of_decide_eq_true (List.mem_filter.mp ha).2 : a < 0).le
  intro a ha
  simpa using (List.mem_filter.mp ha).2

theorem loss_perm (h : x.Perm y) : loss x = loss y :=
  (h.map (fun t => max (-t) 0)).sum_eq

theorem rise_perm (h : x.Perm y) : rise x = rise y :=
  (h.map (fun t => max t 0)).sum_eq

theorem loss_append (x y : List ℝ) : loss (x ++ y) = loss x + loss y := by
  simp [loss]

theorem loss_nn (x : List ℝ) : 0 ≤ loss x :=
  List.sum_nonneg fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact le_max_right _ _

theorem rise_nn (x : List ℝ) : 0 ≤ rise x :=
  List.sum_nonneg fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact le_max_right _ _

theorem loss_take (x : List ℝ) (k : ℕ) : loss (x.take k) + loss (x.drop k) = loss x := by
  rw [← loss_append,List.take_append_drop]

theorem forward_score (x : List ℝ) (h : k ≤ j) : score x k - score x j ≤ loss (x.drop k) := by
  let u := x.drop k
  have he : score x j = score x k + (u.take (j-k)).sum := by
    unfold score u
    rw [← List.sum_append,← List.take_add,Nat.add_sub_of_le h]
  rw [he,mass_sum]
  change _ ≤ loss u
  linarith [loss_take u (j-k),rise_nn (u.take (j-k)),loss_nn (u.drop (j-k))]

/-- A deterministic rule can use only what it has already processed. -/
def Causal (x : List ℝ) (f : List ℝ → ℕ) :=
  (∀ y, y.Perm x → f y ≤ y.length) ∧
  ∀ y z, y.Perm x → z.Perm x → z.take (f y) = y.take (f y) → f z = f y

def Caps (x : List ℝ) (f : List ℝ → ℕ) (r : ℝ) :=
  ∀ y, y.Perm x → ∀ j : ℕ, score y (f y) - score y j ≤ r

def Safe (x : List ℝ) (r : ℝ) (k : ℕ) :=
  k ≤ x.length ∧ loss (x.drop k) ≤ r ∧ ∀ j ≤ k, score x k - score x j ≤ r

def Covers (x : List ℝ) (r : ℝ) :=
  0 ≤ r ∧ ∀ u v, (u ++ v).Perm x → min (loss v) (rise x - loss v) ≤ r

theorem past_identical (he : y.take k = x.take k) (hj : j ≤ k) :
    score y j = score x j := by
  have h := congrArg List.sum (congrArg (List.take j) he)
  change ((y.take k).take j).sum = ((x.take k).take j).sum at h
  rw [List.take_take,List.take_take,min_eq_left hj] at h
  exact h

theorem safe_transfer (hp : y.Perm x) (he : y.take k = x.take k) (hj : j ≤ k)
    (hs : Safe x r j) : Safe y r j := by
  refine ⟨by rw [hp.length_eq]; exact hs.1,?_,?_⟩
  · have h₀ := congrArg loss (congrArg (List.take j) he)
    change loss ((y.take k).take j) = loss ((x.take k).take j) at h₀
    simp only [List.take_take,min_eq_left hj] at h₀
    linarith [loss_take y j,loss_take x j,loss_perm hp,hs.2.1]
  intro i hi
  rw [past_identical he hj,past_identical he (hi.trans hj)]
  exact hs.2.2 i hi

theorem safe_exists (hc : Covers x r) (hp : y.Perm x) : ∃ k, Safe y r k := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range (y.length+1)) (score y)
    ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hi' : i ≤ y.length := Nat.le_of_lt_succ (mem_range.mp hi)
  have hm (j : ℕ) (hj : j ≤ y.length) := hmin j (mem_range.mpr (Nat.lt_succ_of_le hj))
  by_cases h : loss (y.drop i) ≤ r
  · exact ⟨i,hi',h,fun j hj => (sub_nonpos.mpr (hm j (hj.trans hi'))).trans hc.1⟩
  have h₀ := hc.2 (y.take i) (y.drop i) (by rwa [List.take_append_drop])
  have h₁ := (min_le_iff.mp h₀).resolve_left h
  refine ⟨y.length,le_rfl,by simpa [loss] using hc.1,fun j hj => ?_⟩
  have he : score y y.length = score y i + (y.drop i).sum := by
    simp only [score,List.take_length,List.sum_take_add_sum_drop]
  have hu : rise (y.take i) + rise (y.drop i) = rise x := by
    rw [← rise_perm hp]
    unfold rise
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  rw [he,mass_sum]
  linarith [hm j hj,rise_nn (y.take i)]

def firstSafe (r : ℝ) (x : List ℝ) := if h : ∃ i, Safe x r i then Nat.find h else x.length

theorem safe_min (hc : Covers x r) (hp : y.Perm x) :
    Safe y r (firstSafe r y) ∧ ∀ i, Safe y r i → firstSafe r y ≤ i := by
  have h := safe_exists hc hp
  rw [firstSafe,dite_eq_left h]
  exact ⟨Nat.find_spec h,fun _ hi => Nat.find_min' h hi⟩

theorem safe_upper (hc : Covers x r) :
    Causal x (firstSafe r) ∧ Caps x (firstSafe r) r := by
  constructor
  · refine ⟨fun y hp => (safe_min hc hp).1.1,fun y z hy hz he => ?_⟩
    have h := (safe_min hc hz).2 _ (safe_transfer (hz.trans hy.symm) he le_rfl (safe_min hc hy).1)
    exact le_antisymm h ((safe_min hc hy).2 _
      (safe_transfer (hy.trans hz.symm) he.symm h (safe_min hc hz).1))
  intro y hp j
  have h := (safe_min hc hp).1
  rcases le_total j (firstSafe r y) with h'|h'
  · exact h.2.2 _ h'
  exact (forward_score y h').trans h.2.1

theorem necessary_future {f : List ℝ → ℕ} (hf : Causal x f) (hr : Caps x f r)
    (hp : y.Perm x) : loss (y.drop (f y)) ≤ r := by
  let p := y.take (f y)
  let s := y.drop (f y)
  let z := p ++ (early s ++ late s)
  have hl : p.length = f y := by simp [p,min_eq_left (hf.1 y hp)]
  have hz : z.Perm x := by
    have ht := (portions s).1.append_left p
    exact ht.trans (by unfold p s; rwa [List.take_append_drop])
  have he := hf.2 y z hp hz (List.take_left' hl)
  have h := hr z hz (p.length + (early s).length)
  rw [he,score,score,List.take_left' hl] at h
  have h₀ : z.take (p.length + (early s).length) = p ++ early s := by
    unfold z
    rw [← List.append_assoc]
    exact List.take_left' List.length_append
  rw [h₀,List.sum_append,(portions s).2.1] at h
  unfold s at h
  linarith

theorem loss_down (x : List ℝ) (h : ∀ i ∈ x, i ≤ 0) : loss x = -x.sum := by
  have he : rise x = 0 := by
    apply List.sum_eq_zero
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact max_eq_right (h _ hj)
  linarith [mass_sum x]

theorem partition_lower {f : List ℝ → ℕ} (hf : Causal x f) (hr : Caps x f r) :
    Covers x r := by
  refine ⟨by simpa using hr x (.refl _) (f x),?_⟩
  intro u v hp
  let p := early u
  let s := late u ++ late v
  let t := early v
  let y := (p ++ s) ++ t
  have hy : y.Perm x := by
    have he := ((portions u).1.append (portions v).1).trans hp
    have hm := (List.perm_append_comm (l₁:=late v) (l₂:=early v)).append_left (early u ++ late u)
    simp only [List.append_assoc] at hm he
    simpa only [y,p,s,t,List.append_assoc] using hm.trans he
  have ht := (portions v).2.2.2.1
  have ht' : t.sum = -loss v := (portions v).2.1
  rcases le_total (f y) (p ++ s).length with hj | hj
  · apply min_le_of_left_le
    have h := necessary_future hf hr hy
    change loss (((p ++ s) ++ t).drop (f y)) ≤ r at h
    rw [List.drop_append_of_le_length hj,loss_append,loss_down t ht,ht'] at h
    linarith [loss_nn ((p ++ s).drop (f y))]
  apply min_le_of_right_le
  have he : s.sum = rise x := by
    have h₀ := rise_perm hp
    rw [show rise (u ++ v) = rise u + rise v by simp [rise]] at h₀
    rw [show s = _ from rfl,List.sum_append,(portions u).2.2.1,(portions v).2.2.1,h₀]
  have h₀ := hr y hy p.length
  rw [score,score] at h₀
  have h₁ : y.take p.length = p := by unfold y; rw [List.append_assoc,List.take_left]
  rw [h₁] at h₀
  change (((p ++ s) ++ t).take (f y)).sum - p.sum ≤ r at h₀
  rw [List.take_append,List.take_of_length_le hj,List.sum_append,List.sum_append,he] at h₀
  have h₂ : (t.drop (f y - (p ++ s).length)).sum ≤ 0 := by
    have hv := loss_nn (t.drop (f y - (p ++ s).length))
    rw [loss_down _ (fun i hi => ht i (List.mem_of_mem_drop hi))] at hv
    linarith
  linarith [List.sum_take_add_sum_drop t (f y - (p ++ s).length)]

theorem feedback_iff :
    (∃ f, Causal x f ∧ Caps x f r) ↔ Covers x r :=
  ⟨fun ⟨_,hf,hr⟩ => partition_lower hf hr,fun h => ⟨_,safe_upper h⟩⟩

theorem static_insert {x : List ℝ} {r : ℝ} :
    (∃ k, k ≤ x.length ∧ Caps x (fun _ => k) r) ↔ min (loss x) (rise x) ≤ r := by
  constructor
  · rintro ⟨k,hk,h⟩
    let p := late x
    let t := early x
    have he : (p ++ t).Perm x := List.perm_append_comm.trans (portions x).1
    rcases le_total k p.length with hj | hj
    · apply min_le_of_left_le
      have hc : Causal x (fun _ => k) :=
        ⟨fun y hy => hk.trans_eq hy.length_eq.symm,fun _ _ _ _ _ => rfl⟩
      have hv := necessary_future hc h he
      change loss ((p ++ t).drop k) ≤ r at hv
      rw [List.drop_append_of_le_length hj,loss_append,
        loss_down t (portions x).2.2.2.1,(portions x).2.1] at hv
      linarith [loss_nn (p.drop k)]
    apply min_le_of_right_le
    let u := t.take (k - p.length)
    let v := t.drop (k - p.length)
    have hy : ((u ++ p) ++ v).Perm x := by
      refine (List.perm_append_comm.append_right v).trans ?_
      rw [List.append_assoc,show u ++ v = t from List.take_append_drop _ _]
      exact he
    have hu : (u ++ p).length = k := by
      have ht := he.length_eq
      rw [List.length_append] at ht
      rw [List.length_append,show u.length = min (k-p.length) t.length from List.length_take]
      omega
    have h₀ := h _ hy u.length
    change score ((u ++ p) ++ v) k - score ((u ++ p) ++ v) u.length ≤ r at h₀
    rw [score,List.take_left' hu,List.sum_append,score,List.append_assoc,List.take_left] at h₀
    have hp : p.sum = rise x := (portions x).2.2.1
    linarith
  · intro h
    rcases min_le_iff.mp h with h|h
    · refine ⟨0,Nat.zero_le _,fun y hy j => ?_⟩
      have he := forward_score y (Nat.zero_le j)
      rw [List.drop_zero,loss_perm hy] at he
      exact he.trans h
    refine ⟨x.length,le_rfl,fun y hy j => ?_⟩
    change score y x.length - score y j ≤ r
    rw [score,← hy.length_eq,List.take_length,score]
    have h₀ : rise (y.take j) + rise (y.drop j) = rise x := by
      rw [← rise_perm hy]
      unfold rise
      rw [← List.sum_append,← List.map_append,List.take_append_drop]
    linarith [List.sum_take_add_sum_drop y j,mass_sum (y.drop j),loss_nn (y.drop j),rise_nn (y.take j)]

theorem half_threshold (x : List ℝ) :
    ∃ f, Causal x f ∧ Caps x f (rise x / 2) := by
  apply feedback_iff.mpr
  refine ⟨by linarith [rise_nn x],fun u v _ => ?_⟩
  linarith [min_le_left (loss v) (rise x-loss v),min_le_right (loss v) (rise x-loss v)]

theorem partition_test (x : List ℝ) :
    (∃ u v, (u ++ v).Perm x ∧ 2*loss v = rise x) →
    ∀ f, Causal x f → ∀ r, Caps x f r → rise x / 2 ≤ r := by
  rintro ⟨u,v,hp,he⟩ f hf r hr
  have h := (partition_lower hf hr).2 _ _ hp
  rw [show rise x - loss v = loss v by linarith,min_self] at h
  linarith

theorem attained_split (x : List ℝ) :
    ∃ u v, (u ++ v).Perm x ∧ Covers x (min (loss v) (rise x - loss v)) := by
  let V := (x.permutations.flatMap fun z => (List.range (z.length+1)).map
    (fun i => (z.take i,z.drop i))).toFinset
  have mem (u v : List ℝ) : (u,v) ∈ V ↔ (u ++ v).Perm x := by
    simp only [V,List.mem_toFinset,List.mem_flatMap,List.mem_map,List.mem_range,
      List.mem_permutations,Prod.mk.injEq]
    constructor
    · rintro ⟨y,hy,i,_,rfl,rfl⟩
      rwa [List.take_append_drop]
    exact fun hp => ⟨u++v,hp,u.length,by simp,List.take_left,List.drop_left⟩
  have he := (mem x []).mpr (by simp)
  obtain ⟨⟨u,v⟩,h,hmax⟩ := exists_max_image V (fun t => min (loss t.2) (rise x - loss t.2))
    ⟨_,he⟩
  refine ⟨u,v,(mem _ _).mp h,?_,fun a b hp => hmax (a,b) ((mem _ _).mpr hp)⟩
  have h₀ := hmax _ he
  simpa [loss,min_eq_left (rise_nn x)] using h₀

theorem half_iff (x : List ℝ) :
    (∀ f, Causal x f → ∀ r, Caps x f r → rise x / 2 ≤ r) ↔
    ∃ u v, (u ++ v).Perm x ∧ 2*loss v = rise x := by
  refine ⟨?_,partition_test x⟩
  intro h
  obtain ⟨u,v,he,hc⟩ := attained_split x
  have h₀ := h _ (safe_upper hc).1 _ (safe_upper hc).2
  exact ⟨u,v,he,by linarith [(le_min_iff.mp h₀).1,(le_min_iff.mp h₀).2]⟩

end Queue
