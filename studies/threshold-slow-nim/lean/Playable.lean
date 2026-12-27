import Solution

/-!
  Coordinatewise attainability of the playable board. One prescribed
  stack can be used in every round of a longest play until it empties.
-/
namespace Threshold

def height (x : Board) (i : Nat) := x[i]?.getD 0

theorem height_clip (x : Board) (i t : Nat) : height (clip x t) i = min (height x i) t := by
  rw [height, clip, List.getElem?_map, height]
  cases x[i]? <;> simp

theorem Drop.height {x y : Board} {a : Nat} (h : Drop x y a) (i : Nat) :
    Threshold.height y i ≤ Threshold.height x i ∧
    Threshold.height x i ≤ Threshold.height y i + 1 := by
  induction h generalizing i with
  | empty => omega
  | skip v _ ih =>
    cases i with
    | zero => simp [Threshold.height]
    | succ i => exact ih i
  | take v _ ih =>
    cases i with
    | zero => simp [Threshold.height]
    | succ i => exact ih i

theorem Drop.insert {l r y : Board} {a : Nat} (h : Drop (l ++ r) y a) (v : Nat) :
    ∃ p q, y = p ++ q ∧ p.length = l.length ∧
      Drop (l ++ (v+1)::r) (p ++ v::q) (a+1) := by
  induction l generalizing y a with
  | nil => exact ⟨[],y,rfl,rfl,h.take v⟩
  | cons w l ih =>
    rw [List.cons_append] at h
    cases h with
    | skip _ hd =>
      obtain ⟨p,q,rfl,hp,ht⟩ := ih hd
      exact ⟨w::p,q,rfl,by rw [List.length_cons,List.length_cons,hp],ht.skip w⟩
    | take u hd =>
      obtain ⟨p,q,rfl,hp,ht⟩ := ih hd
      exact ⟨u::p,q,rfl,by rw [List.length_cons,List.length_cons,hp],ht.take u⟩

theorem cap_insert (l r : Board) (v m : Nat) :
    cap (l ++ v :: r) m = min v m + cap (l ++ r) m := by
  induction l with
  | nil => exact cap_cons _ _ _
  | cons h l ih => rw [List.cons_append,List.cons_append,cap_cons,cap_cons,ih]; omega

theorem Fits.marked {k m v : Nat} {l r : Board} (hk : 0 < k)
    (h : Fits k (l ++ (v+1)::r) (m+1)) :
    ∃ p q, p.length = l.length ∧ Move k (l ++ (v+1)::r) (p ++ v::q) ∧
      Fits k (p ++ v::q) m := by
  have hs := h.mono (show 1 ≤ m+1 by omega)
  rw [Fits, cap_insert, Nat.mul_one, cap_succ, cap_zero] at hs
  obtain ⟨y,hy,hc⟩ := cheap_drop (show k-1 ≤ tall (l ++ r) 0 by omega) m
  obtain ⟨p,q,rfl,hp,hd⟩ := hy.insert v
  rw [Nat.sub_add_cancel hk] at hd
  refine ⟨p,q,hp,⟨k,Nat.le_refl _,hd⟩,?_⟩
  rw [Fits, cap_insert, Nat.mul_succ, cap_succ] at h
  rw [Fits, cap_insert]
  by_cases ht : k ≤ tall (l ++ r) m
  · have := Nat.le_trans (Nat.mul_le_mul_right m ht) (cap_support (l ++ r) m).1
    omega
  · omega

theorem Fits.focus {k m : Nat} {x : Board} (hk : 0 < k)
    (h : Fits k x (m+1)) (i : Nat) :
    ∃ y, Move k x y ∧ Fits k y m ∧ height y i = height x i - 1 := by
  by_cases hv : height x i = 0
  · obtain ⟨y,hy,hf⟩ := h.first
    have := hy.height i
    exact ⟨y,⟨k,Nat.le_refl _,hy⟩,hf,by omega⟩
  have hi : i < x.length := by
    by_cases h' : x.length ≤ i
    · rw [height, List.getElem?_eq_none h'] at hv; contradiction
    · omega
  have hdec : ∃ l r : Board, ∃ v, x = l ++ (v+1)::r ∧ l.length = i := by
    have he := List.take_append_drop i x
    rw [List.drop_eq_getElem_cons hi] at he
    have hx : height x i = x[i] := by
      rw [height, List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩]; rfl
    exact ⟨x.take i,x.drop (i+1),x[i]-1,by rw [Nat.sub_add_cancel (by omega),he],
      by rw [List.length_take]; omega⟩
  obtain ⟨l,r,v,rfl,rfl⟩ := hdec
  obtain ⟨p,q,hp,hm,hf⟩ := h.marked hk
  refine ⟨_,hm,hf,?_⟩
  rw [height,height,List.getElem?_append_right (by omega : p.length ≤ l.length),
    List.getElem?_append_right (Nat.le_refl _),hp,Nat.sub_self]
  rfl

inductive Finish (k : Nat) : Board → Board → Nat → Prop
  | stop {x} : (∀ y, ¬ Move k x y) → Finish k x x 0
  | next {x y z t} : Move k x y → Finish k y z t → Finish k x z (t+1)

theorem Finish.bounds {k m : Nat} {x z : Board} (h : Finish k x z m) (i : Nat) :
    Path k x m ∧ height x i ≤ height z i + m := by
  induction h with
  | stop => exact ⟨.stop _,by omega⟩
  | next h _ ih =>
    refine ⟨.next h ih.1,?_⟩
    obtain ⟨_,_,hd⟩ := h
    have := hd.height i
    omega

theorem focused_finish {k : Nat} (hk : 0 < k) (x : Board) (i : Nat) :
    ∃ z, Finish k x z (rank k x) ∧ height z i = height x i - rank k x := by
  generalize he : rank k x = m
  induction m generalizing x with
  | zero =>
    exact ⟨x,.stop (fun y hy => by have := hy.rank_lt hk; omega),rfl⟩
  | succ m ih =>
    have ht := fits_rank k x
    rw [he] at ht
    obtain ⟨y,hy,hf,hh⟩ := ht.focus hk i
    have := (rank_iff hk _).mpr hf
    have := hy.rank_lt hk
    obtain ⟨z,hz,he'⟩ := ih y (by omega)
    exact ⟨z,.next hy hz,by omega⟩

/-- The number removed from stack i in the playable board is exactly
    the minimum number left at i over all terminal descendants. -/
theorem unplayable {k : Nat} (hk : 0 < k) (x : Board) (i : Nat) :
    let u := height x i - height (prune k x) i
    (∀ z m, Finish k x z m → u ≤ height z i) ∧
    ∃ z, Finish k x z (rank k x) ∧ height z i = u := by
  dsimp only [prune]
  rw [height_clip]
  constructor
  · intro z m h
    have hb := h.bounds i
    have := (path_iff hk).mp hb.1
    omega
  · obtain ⟨z,hz,he⟩ := focused_finish hk x i
    exact ⟨z,hz,by omega⟩

theorem cap_halves (x : Board) (m : Nat) :
    2 * cap (low x) m ≤ cap x (2*m) ∧ cap x (2*m) ≤ 2 * cap (high x) m := by
  induction x with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons v x ih => simp only [low, high, List.map_cons, cap_cons] at *; omega

theorem floor_le_rank {k : Nat} (hk : 0 < k) (x : Board) :
    2 * floorRank k x ≤ rank k x := by
  rw [rank_iff hk, Fits,
    show k * (2 * floorRank k x) = 2 * (k * floorRank k x) by grind]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (fits_rank k (low x))) (cap_halves x _).1

theorem half_rank_le {k : Nat} (hk : 0 < k) (x : Board) :
    rank k x / 2 ≤ ceilRank k x := by
  let m := rank k x / 2
  have h := (fits_rank k x).mono (show 2*m ≤ rank k x by unfold m; omega)
  rw [Fits, show k*(2*m) = 2*(k*m) by grind] at h
  have := (cap_halves x m).2
  change m ≤ rank k (high x)
  rw [rank_iff hk,Fits]
  omega

theorem prune_floor {k : Nat} (hk : 0 < k) (x : Board) :
    floorRank k (prune k x) = floorRank k x := by
  have hcap (m : Nat) : cap (low (prune k x)) m =
      cap (low x) (min m (rank k x / 2)) := by
    unfold prune
    generalize rank k x = t
    induction x with
    | nil => rfl
    | cons v x ih =>
      change cap (min v t/2 :: low (clip x t)) m = cap (v/2 :: low x) _
      rw [cap_cons,cap_cons,ih]
      omega
  apply Nat.le_antisymm
  · apply rank_compare hk
    intro m
    rw [hcap, ← cap_clip (low x) (Nat.min_le_left m (rank k x/2))]
    exact cap_le _ _
  · change floorRank k x ≤ rank k (low (prune k x))
    have := floor_le_rank hk x
    rw [rank_iff hk, Fits, hcap, Nat.min_eq_left (by omega)]
    exact fits_rank _ _

theorem prune_outcome {k : Nat} (hk : 0 < k) (x : Board) :
    Losing (play k hk) (prune k x) ↔ Losing (play k hk) x := by
  rw [← losing_project hk (prune k x), (prune_fixed hk _).mpr (prune_reduced k x),
    losing_project hk]

theorem prune_remote {k : Nat} (hk : 0 < k) (x : Board) :
    remote k (prune k x) = remote k x := by
  have h := prune_outcome hk x
  rw [losing_iff hk, losing_iff hk] at h
  simp only [remote, h]
  rw [prune_floor hk]

end Threshold
