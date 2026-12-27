import Triangle

/-! Delaying moves and the effect of restricting the allowed cardinalities. -/
namespace Threshold
open Kind

/-- At a fixed selection size, the best attainable residual floor rank
    can be tested at every threshold t. -/
theorem residual {k : Nat} (hk : 0 < k) (x : Board) (a t : Nat) :
    (∃ y, Drop x y a ∧ t ≤ floorRank k y) ↔
    t ≤ floorRank k x ∧ a ≤ tall x 0 ∧ k*t+a ≤ cap (high x) (t+1) := by
  constructor
  · rintro ⟨y,hy,ht⟩
    have hh := hy.interlace t
    rw [floorRank, rank_iff hk, Fits] at ht ⊢
    exact ⟨by omega,hy.bound,by omega⟩
  · rintro ⟨h1,hs,h2⟩
    let g := min a (count t gain x)
    let f := min (a-g) (count t free x)
    let e := a-g-f
    have htot := count_total t x
    have he : e ≤ count t cost x := by unfold e f g; omega
    obtain ⟨y,hd,hc⟩ := select (Nat.min_le_right a _) (Nat.min_le_right (a-g) _) he
    have hsum : g+f+e = a := by unfold e f g; omega
    change Drop x y (g+f+e) at hd
    rw [hsum] at hd
    refine ⟨y,hd,?_⟩
    rw [floorRank, rank_iff hk, Fits] at h1 ⊢
    have := (count_caps t x).2
    unfold Effect at hc
    unfold e f g at hc
    omega

theorem delay_sizes {k : Nat} (hk : 0 < k) {x : Board} (hx : Losing (play k hk) x)
    {m : Nat} (hm : floorRank k x = m+1) (a : Nat) :
    (∃ y, k ≤ a ∧ Drop x y a ∧ remote k x = remote k y + 1) ↔
    k ≤ a ∧ a ≤ tall x 0 ∧ k*m+a ≤ cap (high x) (m+1) := by
  rw [losing_iff hk] at hx
  have hspeed (y : Board) (ha : k ≤ a) (hd : Drop x y a) :
      remote k x = remote k y + 1 ↔ m ≤ floorRank k y := by
    have := Move.interlace hk (show Move k x y from ⟨_,ha,hd⟩)
    rw [remote,remote,ite_eq_left hx]
    split <;> omega
  constructor
  · rintro ⟨y,ha,hd,he⟩
    have ht := (residual hk x a m).mp ⟨y,hd,(hspeed y ha hd).mp he⟩
    exact ⟨ha,ht.2⟩
  · rintro ⟨ha,hs,hc⟩
    obtain ⟨y,hd,he⟩ := (residual hk x a m).mpr ⟨by omega,hs,hc⟩
    exact ⟨y,ha,hd,(hspeed y ha hd).mpr he⟩

abbrev Policy := Board → Nat → Prop

/-- A policy may ban some cardinalities independently at each position. -/
def limited (k : Nat) (hk : 0 < k) (A : Policy) : Arena where
  edge x y := ∃ a, k ≤ a ∧ A x a ∧ Drop x y a
  smaller := by
    rintro x y ⟨a,ha,_,hd⟩
    exact Move.smaller ⟨a,ha,hd⟩ hk

def Same (k n : Nat) (hk : 0 < k) (A : Policy) :=
  ∀ x : Board, x.length = n → (Losing (limited k hk A) x ↔ Losing (play k hk) x)

def Covers (k n : Nat) (A : Policy) :=
  ∀ x : Board, x.length = n → k ≤ pivot k x →
    ∃ a, A x a ∧ k ≤ a ∧ a ≤ tall x 0 ∧ a ≤ pivot k x ∧ pivot k x < a+k

theorem not_losing {G : Arena} {x : Board} (h : ¬ Losing G x) :
    ∃ y, G.edge x y ∧ Losing G y := by
  apply Classical.byContradiction
  intro hn
  apply h
  rw [Losing]
  exact fun y hy hly => hn ⟨y,hy,hly⟩

theorem Covers.correct {k n : Nat} {A : Policy} (h : Covers k n A) (hk : 0 < k)
    (x : Board) (hx : x.length = n) :
    Losing (limited k hk A) x ↔ Losing (play k hk) x := by
  have ih : ∀ y a, Drop x y a → k ≤ a →
      (Losing (limited k hk A) y ↔ Losing (play k hk) y) :=
    fun y _ hy _ => h.correct hk y (hy.length.symm.trans hx)
  constructor
  · intro hl
    apply Classical.byContradiction
    intro hn
    have hp : k ≤ pivot k x := by
      by_cases he : pivot k x < k
      · exact False.elim (hn ((losing_iff hk _).mpr ((equal_iff hk _).mpr he)))
      · omega
    obtain ⟨a,ha,hc⟩ := h x hx hp
    obtain ⟨y,hk',hd,hy⟩ := (winning_sizes hk x a).mpr hc
    rw [Losing] at hl
    exact hl y ⟨a,hk',ha,hd⟩ ((ih _ _ hd hk').mpr hy)
  · intro hl
    rw [Losing] at hl ⊢
    rintro y ⟨a,ha,_,hd⟩ hy
    exact hl y ⟨a,ha,hd⟩ ((ih _ _ hd ha).mp hy)
termination_by x.sum
decreasing_by have := hy.mass; omega

theorem same_iff {k n : Nat} (hk : 0 < k) (A : Policy) :
    Same k n hk A ↔ Covers k n A := by
  constructor
  · intro h x hx hp
    have hn : ¬ Losing (limited k hk A) x := by
      intro hl
      have := (equal_iff hk _).mp ((losing_iff hk x).mp ((h x hx).mp hl))
      omega
    obtain ⟨y,⟨a,ha,hm,hd⟩,hy⟩ := not_losing hn
    exact ⟨a,hm,(winning_sizes hk x a).mp
      ⟨y,ha,hd,(h y (hd.length.symm.trans hx)).mp hy⟩⟩
  · exact fun h => h.correct hk

theorem tall_repeat (r v : Nat) : tall (List.replicate r v) 0 = if v = 0 then 0 else r := by
  induction r with
  | zero => simp [tall]
  | succ r ih =>
    rw [List.replicate_succ,tall,ih]
    split <;> split <;> omega

theorem cap_repeat (r v t : Nat) : cap (List.replicate r v) t = r * min v t := by
  rw [cap,clip,List.map_replicate,List.sum_replicate_nat]

theorem tall_append (x y : Board) (t : Nat) : tall (x ++ y) t = tall x t + tall y t := by
  induction x with
  | nil => simp [tall]
  | cons a x ih => rw [List.cons_append,tall,tall,ih,Nat.add_assoc]

theorem cap_append (x y : Board) (t : Nat) : cap (x ++ y) t = cap x t + cap y t := by
  simp only [cap,clip,List.map_append,List.sum_append]

/-- Witnesses for indispensable cardinalities, with exactly a live stacks. -/
def forcedBoard (k n a : Nat) :=
  List.replicate (n-a) 0 ++
  if a = k then List.replicate k 1
  else List.replicate (a-k-1) 1 ++ List.replicate (k+1) (2*k-1)

theorem forced_size {k n a : Nat} (hk : 0 < k) (ha : k ≤ a) (hn : a ≤ n) :
    let x := forcedBoard k n a
    x.length = n ∧ tall x 0 = a ∧ a ≤ pivot k x ∧ pivot k x < a+k ∧
      (a = k ∨ pivot k x = a+k-1) := by
  have hsum : (k+1)*(k-1) = k*(k-1)+(k-1) := Nat.succ_mul k (k-1)
  have hmul : k*k = k*(k-1)+k := by
    rw [← Nat.mul_succ, show (k-1).succ = k by omega]
  by_cases he : a = k
  · subst a
    let x := forcedBoard k n k
    have hl (t : Nat) : cap (low x) t = 0 := by
      simp only [x,forcedBoard,↓reduceIte,low,List.map_append,List.map_replicate,
        cap_append,cap_repeat]
      simp
    have hm : floorRank k x = 0 := by
      rw [floorRank,rank_eq hk,hl,hl,Nat.mul_one,Nat.mul_zero]; omega
    have hp : pivot k x = k := by
      rw [pivot,hm]
      simp [x,forcedBoard,high,cap_append,cap_repeat]
    change x.length = _ ∧ tall x 0 = _ ∧ k ≤ pivot k x ∧ pivot k x < k+k ∧
      (k = k ∨ pivot k x = k+k-1)
    rw [hp]
    simp [x,forcedBoard,tall_append,tall_repeat]
    omega
  · let x := forcedBoard k n a
    have hl (t : Nat) : cap (low x) t = (k+1) * min (k-1) t := by
      simp [x,forcedBoard,he,low,cap_append,cap_repeat,show (2*k-1)/2 = k-1 by omega]
    have hm : floorRank k x = k-1 := by
      rw [floorRank,rank_eq hk,hl,hl,Nat.sub_add_cancel hk,
        Nat.min_self, Nat.min_eq_left (by omega),hsum]
      omega
    have hp : pivot k x = a+k-1 := by
      rw [pivot,hm,Nat.sub_add_cancel hk]
      have hdiv : (2*k-1+1)/2 = k := by omega
      simp only [x,forcedBoard,ite_eq_right he,high,List.map_append,List.map_replicate,
        cap_append,cap_repeat,hdiv]
      rw [show min ((0+1)/2) k = 0 by omega, show min ((1+1)/2) k = 1 by omega,
        Nat.min_self,Nat.mul_zero,Nat.mul_one,Nat.succ_mul]
      omega
    change x.length = _ ∧ tall x 0 = _ ∧ a ≤ pivot k x ∧ pivot k x < a+k ∧
      (a = k ∨ pivot k x = a+k-1)
    rw [hp]
    simp [x,forcedBoard,he,tall_append,tall_repeat,show 2*k-1 ≠ 0 by omega]
    omega

theorem indispensable {k n a : Nat} (hk : 0 < k) (ha : k ≤ a) (hn : a ≤ n) (b : Nat) :
    (∃ y, k ≤ b ∧ Drop (forcedBoard k n a) y b ∧ Losing (play k hk) y) ↔ b = a := by
  rw [winning_sizes hk]
  have := forced_size hk ha hn
  omega

theorem static_iff {k n : Nat} (hk : 0 < k) (A : Nat → Prop) :
    Same k n hk (fun _ a => A a) ↔ ∀ a, k ≤ a → a ≤ n → A a := by
  rw [same_iff hk]
  constructor
  · intro h a ha hn
    obtain ⟨hl,_,hp,_⟩ := forced_size hk ha hn
    obtain ⟨b,hb,hc⟩ := h _ hl (by omega)
    have he := (indispensable hk ha hn b).mp ((winning_sizes hk _ _).mpr hc)
    exact he ▸ hb
  · intro h x hx ht
    have hn : ¬ Losing (play k hk) x := by
      rw [losing_iff hk]
      exact fun hp => by have := (equal_iff hk x).mp hp; omega
    obtain ⟨y,⟨a,ha,hd⟩,hy⟩ := not_losing hn
    have hb := hd.bound
    have := tall_le x 0
    exact ⟨a,h a ha (by omega),(winning_sizes hk x a).mp ⟨y,ha,hd,hy⟩⟩

end Threshold
