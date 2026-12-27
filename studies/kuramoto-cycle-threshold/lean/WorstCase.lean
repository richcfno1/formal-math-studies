import Closure

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock
variable {n k : ℕ} {s r w : ℝ} {x : Fin n → ℝ}

def score (n k : ℕ) (s r : ℝ) := value n (n-1 : ℝ) k s r

theorem size_real (hn : 3 ≤ n) : (3 : ℝ) ≤ n := by exact_mod_cast hn

theorem pin_size (p : Fin n) :
    (((univ : Finset (Fin n)).erase p).card : ℝ) = (n : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.cast_sub (by have := p.isLt; omega), Nat.cast_one]

theorem card_limit : 2*k ≤ n ↔ 2*(k : ℝ) ≤ n := by
  norm_cast

theorem score_lower (hn : 3 ≤ n) (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hx : Load x r) (p : Fin n) :
    ∃ k : ℕ, 2*k ≤ n ∧ score n k s r ≤ upper s x p := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨p,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ x ne
  let y := fun j => x j + (s - x i)
  let S := (univ : Finset (Fin n)).erase i
  have hc : (S.card : ℝ) = n - 1 := pin_size i
  have hy : y i = s := by unfold y; ring
  have hb (j) : tip s r ≤ y j ∧ y j ≤ s := by
    unfold y tip
    constructor <;> linarith [(abs_le.mp (hx.2 j)).1, (abs_le.mp (hx.2 i)).2, hi j (mem_univ _)]
  have hm : (S.card : ℝ)*s - n*r ≤ ∑ j ∈ S, y j := by
    have h := sum_erase_add univ y (mem_univ i)
    change (∑ j ∈ S, y j) + y i = _ at h
    rw [hy, show (∑ j, y j) = (n : ℝ) * (s - x i) by
      simp [y, sum_add_distrib, hx.1, mul_sub]] at h
    rw [hc]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hx.2 i)).2 (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨k,hk,hv⟩ := profile_lower (Nat.cast_nonneg n) (by linarith [size_real hn])
    hs hr hrs hb hm
  rw [hc, sub_sub_cancel] at hv
  have he : upper s x i = arcsin s + angle S y := by
    change (∑ j, arcsin (y j)) = _
    rw [← add_sum_erase _ _ (mem_univ i), hy]
    rfl
  refine ⟨k,card_limit.mpr hk,le_trans ?_ (show upper s x i ≤ upper s x p from ?_)⟩
  · rwa [he, score, ← one_mul (arcsin s)]
  · unfold upper turn
    refine sum_le_sum fun j _ => arcsin_le_arcsin ?_
    linarith [hi p (mem_univ _)]

theorem score_witness (hn : 3 ≤ n) (hk : 2*k ≤ n) (hr : 0 ≤ r) (s : ℝ) :
    ∃ x : Fin n → ℝ, Load x r ∧ ∃ p, x p = r ∧ upper s x p = score n k s r := by
  let p : Fin n := ⟨0, by omega⟩
  let S := (univ : Finset (Fin n)).erase p
  have hc : (S.card : ℝ) = n - 1 := pin_size p
  have hnr := size_real hn
  have hkr := card_limit.mp hk
  have hm : (k : ℝ) < n-1 := by linarith
  have hkS : k ≤ S.card := by exact_mod_cast (show (k : ℝ) ≤ S.card by linarith)
  obtain ⟨T,ht,htk⟩ := exists_subset_card_eq hkS
  let v := level n (n-1) k s r
  let y := fun j => if j = p then s else if j ∈ T then tip s r else v
  let z := fun j => y j + r - s
  have hp : y p = s := by simp [y]
  have hz : z p = r := by unfold z; rw [hp]; ring
  have hf : ∀ j ∈ S, y j = if j ∈ T then tip s r else v :=
    fun _ hj => ite_eq_right (mem_erase.mp hj).1
  refine ⟨z,⟨?_,?_⟩,p,hz,?_⟩
  · have hsum := sum_split ht hf (fun t => t)
    rw [htk,hc] at hsum
    have hh : (∑ j, y j) = (n : ℝ)*(s-r) := by
      rw [← add_sum_erase _ _ (mem_univ p), hp, hsum]
      unfold v
      linarith [mass_identity hm n s r]
    simp only [z, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin, hh]
    ring
  · intro j
    have hh : tip s r ≤ y j ∧ y j ≤ s := by
      unfold y
      split
      · unfold tip; constructor <;> linarith
      split
      · unfold tip; constructor <;> linarith
      exact level_bounds (by linarith) hkr hm hr s
    unfold tip at hh
    unfold z
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hq (j) : z j + (s - z p) = y j := by rw [hz]; unfold z; ring
    simp only [upper, turn, hq]
    rw [← add_sum_erase _ _ (mem_univ p), hp, sum_split ht hf arcsin, htk, hc, score, value]
    unfold v
    ring

theorem robust_iff (hn : 3 ≤ n) (hs : s ≤ 1) (hr : 0 ≤ r) (hrs : r ≤ s) :
    Robust n s r w ↔ ∀ k : ℕ, 2*k ≤ n → |w| ≤ score n k s r := by
  have cl := fun {x : Fin n → ℝ} (hx : Load x r) =>
    closure_test (w := w) (by omega) (hr.trans hrs) hs hrs hx
  constructor
  · intro h k hk
    obtain ⟨y,hy,p,_,he⟩ := score_witness hn hk hr s
    have hh := ((cl (flip_load hy)).mp (h _ (flip_load hy)) p).2
    rw [neg_neg, he] at hh
    rw [abs_le, ← he]
    exact ⟨by linarith, ((cl hy).mp (h _ hy) p).1⟩
  · intro h x hx
    apply (cl hx).mpr
    intro i
    obtain ⟨j,hj,hu⟩ := score_lower hn hs hr hrs hx i
    obtain ⟨k,hk,hl⟩ := score_lower hn hs hr hrs (flip_load hx) i
    exact ⟨(le_abs_self w).trans ((h j hj).trans hu),
      (neg_le_abs w).trans ((h k hk).trans hl)⟩

end PhaseLock
