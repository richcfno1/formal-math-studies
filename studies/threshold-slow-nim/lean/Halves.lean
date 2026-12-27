import Rules

/-! Half heights and exact changes at a fixed cut. -/
namespace Threshold

def low (x : Board) := x.map (fun a => a/2)
def high (x : Board) := x.map (fun a => (a+1)/2)

def floorRank (k : Nat) (x : Board) := rank k (low x)
def ceilRank (k : Nat) (x : Board) := rank k (high x)

theorem low_le_high (x : Board) (t : Nat) : cap (low x) t ≤ cap (high x) t := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons a x ih =>
    change cap (a/2::low x) t ≤ cap ((a+1)/2::high x) t
    rw [cap_cons, cap_cons]; omega

theorem rank_order {k : Nat} (hk : 0 < k) (x : Board) : floorRank k x ≤ ceilRank k x :=
  rank_compare hk (low_le_high x)

theorem Drop.interlace {x y : Board} {a : Nat} (h : Drop x y a) (t : Nat) :
    cap (low y) t ≤ cap (low x) t ∧ cap (low x) t ≤ cap (high y) t ∧
    cap (low y) t + a ≤ cap (high x) (t+1) := by
  induction h with
  | empty => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | skip _ _ ih =>
    simp only [low, high, List.map_cons, cap_cons] at *
    omega
  | take _ _ ih =>
    simp only [low, high, List.map_cons, cap_cons] at *
    omega

theorem Move.interlace {k : Nat} (hk : 0 < k) {x y : Board} (h : Move k x y) :
    floorRank k y ≤ floorRank k x ∧ floorRank k x ≤ ceilRank k y ∧
    floorRank k y < ceilRank k x := by
  obtain ⟨a,ha,hd⟩ := h
  refine ⟨rank_compare hk (fun t => (hd.interlace t).1),
    rank_compare hk (fun t => (hd.interlace t).2.1), ?_⟩
  change rank k (low y) + 1 ≤ rank k (high x)
  rw [rank_iff hk, Fits, Nat.mul_succ]
  have hf : k*rank k (low y) ≤ cap (low y) (rank k (low y)) := fits_rank _ _
  have := (hd.interlace (rank k (low y))).2.2
  omega

/-- Each positive heap lies in one of three classes at the cut m. -/
inductive Kind where
  | gain | free | cost
  deriving DecidableEq

open Kind

/-- Input h denotes a heap of height h+1. -/
def kind (m h : Nat) : Kind :=
  if 2*m < h then free else if h%2 = 0 then gain else cost

def mark (c b : Kind) := if c = b then 1 else 0

def count (m : Nat) (c : Kind) : Board → Nat
  | [] => 0
  | 0::x => count m c x
  | (h+1)::x => mark c (kind m h) + count m c x

theorem count_total (m : Nat) (x : Board) :
    count m gain x + count m free x + count m cost x = tall x 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a with
    | zero => rw [count, count, count, tall, ite_eq_right (by omega)]; omega
    | succ a =>
      rw [count, count, count, tall, ite_eq_left (by omega)]
      cases kind m a <;> simp [mark] <;> omega

theorem count_caps (m : Nat) (x : Board) :
    cap (low x) (m+1) = cap (low x) m + count m free x ∧
    cap (high x) (m+1) = cap (low x) m + count m free x + count m gain x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a x ih =>
    cases a with
    | zero =>
      simp only [count, low, high, List.map_cons, cap_cons] at *
      omega
    | succ a =>
      simp only [count, low, high, List.map_cons, cap_cons, kind] at *
      split
      · simp [mark]; omega
      · split <;> simp [mark] <;> omega

/-- The effect of selecting g gain stacks and e cost stacks. -/
def Effect (m : Nat) (x y : Board) (g e : Nat) :=
  cap (low y) m + e = cap (low x) m ∧
  cap (high y) (m+1) + g = cap (high x) (m+1)

theorem Effect.skip {m g e : Nat} {x y : Board} (h : Effect m x y g e) (v : Nat) :
    Effect m (v::x) (v::y) g e := by
  simp only [Effect, low, high, List.map_cons, cap_cons] at *
  omega

theorem Effect.take {m g e : Nat} {x y : Board} (h : Effect m x y g e) (v : Nat) :
    Effect m ((v+1)::x) (v::y) (mark gain (kind m v)+g) (mark cost (kind m v)+e) := by
  simp only [Effect, low, high, List.map_cons, cap_cons, kind] at *
  split
  · simp [mark]; omega
  · split <;> simp [mark] <;> omega

theorem Drop.account {x y : Board} {a : Nat} (h : Drop x y a) (m : Nat) :
    ∃ g f e, g ≤ count m gain x ∧ f ≤ count m free x ∧ e ≤ count m cost x ∧
      a = g+f+e ∧ Effect m x y g e := by
  induction h with
  | empty => exact ⟨0,0,0,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl,rfl,rfl⟩
  | skip a _ ih =>
    obtain ⟨g,f,e,hg,hf,he,ha,hd⟩ := ih
    refine ⟨g,f,e,?_,?_,?_,ha,hd.skip a⟩
    all_goals cases a <;> rw [count] <;> omega
  | take v _ ih =>
    obtain ⟨g,f,e,hg,hf,he,ha,hd⟩ := ih
    refine ⟨_,mark free (kind m v)+f,_,?_,?_,?_,?_,hd.take v⟩
    · rw [count]; omega
    · rw [count]; omega
    · rw [count]; omega
    · cases kind m v <;> simp [mark] <;> omega

theorem select {x : Board} {m g f e : Nat} (hg : g ≤ count m gain x)
    (hf : f ≤ count m free x) (he : e ≤ count m cost x) :
    ∃ y, Drop x y (g+f+e) ∧ Effect m x y g e := by
  induction x generalizing g f e with
  | nil =>
    rw [count] at hg hf he
    rw [show g = 0 by omega, show f = 0 by omega, show e = 0 by omega]
    exact ⟨[], .empty, rfl, rfl⟩
  | cons a x ih =>
    have skip (h1 : g ≤ count m gain x) (h2 : f ≤ count m free x)
        (h3 : e ≤ count m cost x) : ∃ y, Drop (a::x) y (g+f+e) ∧ Effect m (a::x) y g e := by
      obtain ⟨y,hy,hd⟩ := ih h1 h2 h3
      exact ⟨_,hy.skip a,hd.skip a⟩
    cases a with
    | zero => exact skip hg hf he
    | succ a =>
      rw [count] at hg hf he
      cases h : kind m a with
      | gain =>
        simp [h,mark] at hg hf he
        by_cases h0 : g = 0
        · exact skip (by omega) hf he
        obtain ⟨y,hy,hd⟩ := ih (show g-1 ≤ count m gain x by omega) hf he
        have ht := hd.take a
        simp [h,mark,show 1+(g-1) = g by omega] at ht
        exact ⟨_,by rw [show g+f+e = (g-1+f+e)+1 by omega]; exact hy.take a,ht⟩
      | free =>
        simp [h,mark] at hg hf he
        by_cases h0 : f = 0
        · exact skip hg (by omega) he
        obtain ⟨y,hy,hd⟩ := ih hg (show f-1 ≤ count m free x by omega) he
        have ht := hd.take a
        simp [h,mark] at ht
        exact ⟨_,by rw [show g+f+e = (g+(f-1)+e)+1 by omega]; exact hy.take a,ht⟩
      | cost =>
        simp [h,mark] at hg hf he
        by_cases h0 : e = 0
        · exact skip hg hf (by omega)
        obtain ⟨y,hy,hd⟩ := ih hg hf (show e-1 ≤ count m cost x by omega)
        have ht := hd.take a
        simp [h,mark,show 1+(e-1) = e by omega] at ht
        exact ⟨_,by rw [show g+f+e = (g+f+(e-1))+1 by omega]; exact hy.take a,ht⟩

end Threshold
