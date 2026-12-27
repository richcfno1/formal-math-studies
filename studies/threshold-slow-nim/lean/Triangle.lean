import Playable

/-!
  The reduced-position grid in Dufour and Heubach, Conjecture 1.
  The central row is included under the same inequalities as the rest.
-/
namespace Threshold

def odds (x : Board) := (x.map (fun a => a%2)).sum

def residue (k : Nat) (x : Board) := x.sum % (2*k)

/-- The three classes as printed in Conjecture 1. -/
def Printed (k : Nat) (x : Board) : Prop :=
  let s := residue k x
  let o := odds x
  (s%2 = o%2 ∧ s < k-1 ∧ o ≤ s) ∨
  (s = k-1 ∧ o%2 = x.length%2 ∧ 1 ≤ o ∧ o ≤ k-1) ∨
  (s%2 = o%2 ∧ k-1 < s ∧ s < 2*k-1 ∧ o ≤ 2*(k-1)-s)

/-- The corrected grid. Its two sloping boundaries meet at s=k-1. -/
def Triangle (k : Nat) (x : Board) : Prop :=
  odds x ≤ residue k x ∧ residue k x + odds x ≤ 2*(k-1)

theorem half_sums (x : Board) :
    2*(low x).sum + odds x = x.sum ∧ 2*(high x).sum = x.sum + odds x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons v x ih => simp only [low,high,odds,List.map_cons,List.sum_cons] at *; omega

theorem same_parity (k : Nat) (x : Board) : residue k x % 2 = odds x % 2 := by
  have := half_sums x
  rw [residue, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 k)]
  omega

theorem reduced_half_caps {k : Nat} (hk : 0 < k) {x : Board} (hx : Reduced k x) :
    let q := rank k x / 2
    cap (low x) q = (low x).sum ∧ cap (high x) (q+1) = (high x).sum := by
  have hmax : ∀ a ∈ x, a ≤ rank k x := by
    intro a ha
    rw [reduced_rank hk hx, Nat.le_div_iff_mul_le hk, Nat.mul_comm]
    exact hx _ ha
  constructor <;> apply cap_full <;> intro a ha
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have := hmax _ hv
    omega
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have := hmax _ hv
    omega

theorem reduced_equal {k : Nat} (hk : 0 < k) {x : Board} (hx : Reduced k x) :
    EqualRanks k x ↔ Triangle k x := by
  let q := rank k x / 2
  have hl : floorRank k x ≤ q := by
    have := floor_le_rank hk x
    unfold q; omega
  have hu : q ≤ ceilRank k x := half_rank_le hk x
  have he : EqualRanks k x ↔ q ≤ floorRank k x ∧ ceilRank k x < q+1 := by
    unfold EqualRanks; omega
  have hf : q ≤ floorRank k x ↔ k*q ≤ (low x).sum := by
    rw [floorRank,rank_iff hk,Fits,(reduced_half_caps hk hx).1]
  have hc : ceilRank k x < q+1 ↔ (high x).sum < k*(q+1) := by
    rw [ceilRank,rank_lt hk,(reduced_half_caps hk hx).2]
  have hs : 2*(k*q) + residue k x = x.sum := by
    unfold q
    rw [reduced_rank hk hx,Nat.div_div_eq_div_mul,Nat.mul_comm k 2,← Nat.mul_assoc]
    exact Nat.div_add_mod _ _
  have := half_sums x
  rw [he,hf,hc,Nat.mul_succ,Triangle]
  omega

theorem grid {k : Nat} (hk : 0 < k) {x : Board} (hx : Reduced k x) :
    Losing (playable k hk) x ↔ Triangle k x := by
  have he := losing_project hk x
  rw [(prune_fixed hk x).mpr hx] at he
  rw [he, losing_iff hk]
  exact reduced_equal hk hx

theorem grid_all {k : Nat} (hk : 0 < k) (x : Board) :
    Losing (play k hk) x ↔ Triangle k (prune k x) := by
  rw [← losing_project hk, grid hk (prune_reduced k x)]

theorem remote_grid {k : Nat} (hk : 0 < k) {x : Board} (hx : Reduced k x)
    (hp : Triangle k x) : remote k x = 2 * (x.sum / (2*k)) := by
  have he := (reduced_equal hk hx).mpr hp
  have hl := floor_le_rank hk x
  have hu := half_rank_le hk x
  unfold EqualRanks at he
  have hh : floorRank k x = rank k x / 2 := by omega
  rw [remote,ite_eq_left he,hh,reduced_rank hk hx,Nat.div_div_eq_div_mul,Nat.mul_comm k 2]
  omega

/-- Exact error locus. The published grid has no false positives. -/
theorem printed_iff {k : Nat} (hk : 0 < k) {x : Board} (hx : Reduced k x) :
    Printed k x ↔ Losing (playable k hk) x ∧
      (residue k x = k-1 → 1 ≤ odds x ∧ odds x % 2 = x.length % 2) := by
  rw [grid hk hx]
  have := same_parity k x
  unfold Printed Triangle
  dsimp only
  omega

def Accurate (k n : Nat) (hk : 0 < k) :=
  ∀ x : Board, x.length = n → Reduced k x → (Printed k x ↔ Losing (playable k hk) x)

theorem sum_bound (m : Nat) (x : Board) (h : ∀ a ∈ x, a ≤ m) : x.sum ≤ x.length*m := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have := h a List.mem_cons_self
    have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]; omega

theorem central_empty {k : Nat} (hk : 1 < k) {x : Board}
    (hn : x.length = k) (hx : Reduced k x) : residue k x ≠ k-1 := by
  have hsum := sum_bound (x.sum/k) x (fun a ha => by
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]; exact hx _ ha)
  rw [hn] at hsum
  have := Nat.div_add_mod x.sum k
  have hm : residue k x % k = x.sum % k := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2)
  intro he
  rw [he,Nat.mod_eq_of_lt (by omega)] at hm
  omega

/-- Full-support witnesses with k+1+r stacks, in nondecreasing order. -/
def witness (k r : Nat) : Board :=
  List.replicate r (2*k) ++ (3*k-1) :: List.replicate k (4*k)

theorem witness_data {k : Nat} (hk : 0 < k) (r : Nat) :
    (witness k r).length = k+1+r ∧ (∀ v ∈ witness k r, 0 < v) ∧
    Reduced k (witness k r) ∧ residue k (witness k r) = k-1 ∧
    odds (witness k r) = (k-1)%2 := by
  have hm : (witness k r).sum = r*(2*k) + (3*k-1 + k*(4*k)) := by
    rw [witness,List.sum_append,List.sum_replicate_nat,List.sum_cons,List.sum_replicate_nat]
  have hb : ∀ v ∈ witness k r, 0 < v ∧ v ≤ 4*k := by
    intro v hv
    simp only [witness,List.mem_append,List.mem_replicate,List.mem_cons] at hv
    omega
  refine ⟨by simp [witness]; omega, fun v hv => (hb _ hv).1, ?_, ?_, ?_⟩
  · intro v hv
    apply Nat.le_trans (Nat.mul_le_mul_left k (hb _ hv).2)
    rw [hm]; omega
  · have he : (witness k r).sum = (k-1) + (r+1+2*k)*(2*k) := by
      rw [hm, Nat.add_mul, Nat.add_mul r, Nat.one_mul,
        show (2*k)*(2*k) = k*(4*k) by grind]
      omega
    rw [residue,he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  · simp only [odds,witness,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate_nat,List.map_cons,List.sum_cons]
    rw [show 2*k%2 = 0 by omega,show 4*k%2 = 0 by omega,Nat.mul_zero,Nat.mul_zero]
    omega

theorem witness_failure {k : Nat} (hk : 0 < k) (r : Nat)
    (hbad : ¬ (k%2 = 0 ∧ (k+1+r)%2 = 1)) :
    Losing (playable k hk) (witness k r) ∧ ¬ Printed k (witness k r) := by
  obtain ⟨hn,_,hx,hs,ho⟩ := witness_data hk r
  rw [printed_iff hk hx,grid hk hx,Triangle]
  omega

/-- For a fixed board width, decide whether every reduced position
    is classified correctly by the published three rows. -/
theorem accurate_iff {k n : Nat} (hk : 0 < k) (hn : k ≤ n) :
    Accurate k n hk ↔ 1 < k ∧ (n = k ∨ k%2 = 0 ∧ n%2 = 1) := by
  constructor
  · intro h
    have hk' : 1 < k := by
      by_cases he : k = 1
      · subst k
        let x := List.replicate n 0
        have hx : Reduced 1 x := by
          intro a ha
          rw [(List.mem_replicate.mp ha).2]; omega
        have hs : residue 1 x = 0 := by simp [residue,x]
        have ho : odds x = 0 := by simp [odds,x]
        have h1 := h x (List.length_replicate) hx
        rw [printed_iff hk hx,grid hk hx,Triangle] at h1
        omega
      · omega
    refine ⟨hk',?_⟩
    by_cases he : n = k
    · exact Or.inl he
    right
    apply Classical.byContradiction
    intro hbad
    let r := n-k-1
    have hr : k+1+r = n := by unfold r; omega
    obtain ⟨hl,_,hx,_⟩ := witness_data hk r
    obtain ⟨hp,hf⟩ := witness_failure hk r (by rw [hr]; exact hbad)
    exact hf ((h _ (hl.trans hr) hx).mpr hp)
  · rintro ⟨hk',hp⟩ x hl hx
    rw [printed_iff hk hx]
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    intro hs
    rcases hp with rfl | hp
    · exact False.elim (central_empty hk' hl hx hs)
    · have := same_parity k x
      omega

end Threshold
