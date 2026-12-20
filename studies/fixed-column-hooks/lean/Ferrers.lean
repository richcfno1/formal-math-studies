import Rows

namespace ColumnHooks
open List

/-- A Young diagram with the row containing the marked cell in column d+1 singled out.
The total size is n+k, where k is the hook length. -/
structure Hook (d k n : ℕ) where
  top : List ℕ
  arm : ℕ
  bot : List ℕ
  orderTop : Down top
  orderBot : Down bot
  upper : ∀ a ∈ top, d+arm < a
  lower : ∀ a ∈ bot, 0 < a ∧ a ≤ d+arm+1
  cell : arm + (high d bot).length + 1 = k
  weight : top.sum + (d+arm+1) + bot.sum = n+k

/-- A partition of n with one designated occurrence of part d. -/
structure Mark (d n : ℕ) where
  pre : List ℕ
  post : List ℕ
  orderPre : Down pre
  orderPost : Down post
  upper : ∀ a ∈ pre, d ≤ a
  lower : ∀ a ∈ post, 0 < a ∧ a ≤ d
  weight : pre.sum+d+post.sum = n

variable {d k n : ℕ}

theorem hook_shape (H : Hook d k n) :
    Down (H.top ++ (d+H.arm+1) :: H.bot) ∧
    (H.top ++ (d+H.arm+1) :: H.bot).sum = n+k := by
  constructor
  · refine pairwise_append.mpr ⟨H.orderTop, ?_, ?_⟩
    · exact pairwise_cons.mpr ⟨fun b hb => (H.lower _ hb).2, H.orderBot⟩
    · intro a ha b hb
      have := H.upper _ ha
      rcases mem_cons.mp hb with rfl | hb
      · omega
      · have := H.lower _ hb; omega
  · rw [sum_append, sum_cons, ← add_assoc, H.weight]

theorem mark_shape (M : Mark d n) :
    Down (M.pre ++ d :: M.post) ∧ (M.pre ++ d :: M.post).sum = n := by
  constructor
  · refine pairwise_append.mpr ⟨M.orderPre, ?_, ?_⟩
    · exact pairwise_cons.mpr ⟨fun b hb => (M.lower _ hb).2, M.orderPost⟩
    · intro a ha b hb
      have := M.upper _ ha
      rcases mem_cons.mp hb with rfl | hb
      · omega
      · have := M.lower _ hb; omega
  · rw [sum_append, sum_cons, ← add_assoc, M.weight]

def strip (H : Hook d k n) := (high d H.bot).map Nat.pred

theorem strip_bounds (H : Hook d k n) (a : ℕ) (ha : a ∈ strip H) :
    d ≤ a ∧ a ≤ d+H.arm := by
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  obtain ⟨h₁,h₂⟩ := (mem_high _).mp hb
  have := H.lower _ h₁
  rw [Nat.pred_eq_sub_one]
  omega

theorem strip_restore (H : Hook d k n) :
    (strip H).map Nat.succ = high d H.bot :=
  restore fun a ha => Nat.zero_lt_of_lt ((mem_high a).mp ha).2

/-- Delete the hook and mark the d surviving cells of its row, after all
shortened leg rows. -/
def eraseHook (H : Hook d k n) : Mark d n where
  pre := H.top ++ strip H
  post := low d H.bot
  orderPre := by
    refine pairwise_append.mpr ⟨H.orderTop, pairwise_map.mpr ?_, ?_⟩
    · exact (H.orderBot.filter _).imp fun {_ _} h => Nat.pred_le_pred h
    · intro a ha b hb
      have := H.upper _ ha
      have := strip_bounds H _ hb
      omega
  orderPost := H.orderBot.filter _
  upper := by
    intro a ha
    rcases mem_append.mp ha with ha|ha
    · have := H.upper _ ha; omega
    · exact (strip_bounds _ _ ha).1
  lower := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := (mem_low _).mp ha
    exact ⟨(H.lower _ h₁).1,h₂⟩
  weight := by
    have h := H.weight
    rw [← cut H.orderBot d, sum_append, ← strip_restore, sum_succ] at h
    have h' := H.cell
    have : (strip H).length = (high d H.bot).length := length_map _
    rw [sum_append]
    omega

theorem recover_cut (H : Hook d k n) :
    high (d+H.arm) (eraseHook H).pre = H.top ∧
      low (d+H.arm) (eraseHook H).pre = strip H :=
  split_cut H.upper fun _ hb => (strip_bounds _ _ hb).2

/-- For fixed output and fixed arm j, the required size of the original hook. -/
def score (M : Mark d n) (j : ℕ) := j + (low (d+j) M.pre).length + 1

theorem score_strict (M : Mark d n) : StrictMono (score M) := by
  intro i j hij
  have := length_low M.pre (show d+i ≤ d+j by omega)
  unfold score
  omega

theorem score_erase (H : Hook d k n) : score (eraseHook H) H.arm = k := by
  rw [score, (recover_cut H).2, strip, length_map, H.cell]

theorem erase_injective : Function.Injective (eraseHook (d := d) (k := k) (n := n)) := by
  intro H K he
  have hj := score_erase H
  rw [he] at hj
  have hj' := (score_strict _).injective (hj.trans (score_erase K).symm)
  have htop := (recover_cut H).1
  have hm := (recover_cut H).2
  rw [he, hj', (recover_cut K).1] at htop
  rw [he, hj', (recover_cut K).2] at hm
  have hb : H.bot = K.bot := by
    have hp : low d H.bot = low d K.bot := congrArg Mark.post he
    rw [← cut H.orderBot d, ← cut K.orderBot d, hp, ← strip_restore H,
      ← strip_restore K, hm]
  symm at htop
  cases H; cases K; congr

end ColumnHooks
