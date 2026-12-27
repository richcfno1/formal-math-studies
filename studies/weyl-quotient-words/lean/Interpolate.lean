import Masks
import Mathlib.Algebra.Polynomial.Roots

/-! A monic gain polynomial saves one observation in interpolation. -/
namespace WeylWalk
open Step Finset Polynomial
noncomputable section
variable (K : Type) [Field K]

/-- Free variable = input position. The offset follows the integer walk. -/
def amplitude : Word → K → K[X]
  | [], _ => 1
  | U :: w, t => amplitude w (t+1)
  | D :: w, t => (X + C t) * amplitude w (t-1)

theorem amplitude_degree (w : Word) (t : K) :
    (amplitude K w t).Monic ∧ (amplitude K w t).natDegree = falls w := by
  induction w generalizing t with
  | nil => simp [amplitude,falls,monic_one]
  | cons s w ih =>
    cases s
    · exact ih _
    obtain ⟨hm,hd⟩ := ih (t-1)
    exact ⟨(monic_X_add_C t).mul hm,by
      rw [falls,amplitude,(monic_X_add_C t).natDegree_mul hm,natDegree_X_add_C,hd,add_comm]⟩

theorem amplitude_eval (w : Word) (t z : K) (i : ℕ) (h : z+t = i) :
    (amplitude K w t).eval z = (gain 0 w i : K) := by
  induction w generalizing t i with
  | nil => simp [amplitude,gain]
  | cons s w ih =>
    cases s
    · rw [amplitude,gain,next,ih _ (i+1) (by rw [←add_assoc,h,Nat.cast_add_one])]
      simp [weight]
    rw [amplitude,eval_mul,eval_add,eval_X,eval_C,h,gain,next,weight,Nat.cast_mul]
    cases i with
    | zero => simp
    | succ i =>
      rw [ih _ i (by rw [←add_sub_assoc,h,Nat.cast_add_one,add_sub_cancel_right]), Nat.add_sub_cancel]

variable {p : ℕ} [CharP K p] {T : Finset ℕ} {w v : Word}

theorem interpolate (ht : T ⊆ range p) (hs : falls w = falls v) (hn : falls w ≤ T.card)
    (he : ∀ i ∈ T, Nat.ModEq p (gain 0 w i) (gain 0 v i)) :
    amplitude K w 0 = amplitude K v 0 := by
  classical
  obtain ⟨hm,hd⟩ := amplitude_degree K w 0
  obtain ⟨hm',hd'⟩ := amplitude_degree K v 0
  by_contra h
  have hz := sub_ne_zero.mpr h
  have hl := degree_sub_lt_left (by rw [degree_eq_natDegree hm.ne_zero,
    degree_eq_natDegree hm'.ne_zero,hd,hd',hs]) hm.ne_zero (hm.trans hm'.symm)
  rw [degree_eq_natDegree hz,degree_eq_natDegree hm.ne_zero,hd,
    Nat.cast_lt] at hl
  let A := T.image (fun i : ℕ => (i : K))
  have hc : A.card = T.card := card_image_of_injOn (fun i hi j hj hij =>
    CharP.natCast_injOn_Iio K p (mem_range.mp (ht hi)) (mem_range.mp (ht hj)) hij)
  have ha : A.val ⊆ (amplitude K w 0 - amplitude K v 0).roots := by
    intro z hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show z ∈ A from hz')
    rw [mem_roots hz,IsRoot,eval_sub,sub_eq_zero,
      amplitude_eval K w 0 _ i (add_zero _),amplitude_eval K v 0 _ i (add_zero _)]
    exact (CharP.natCast_eq_natCast K p).mpr (he i hi)
  exact hl.not_ge (hn.trans (hc.symm.trans_le (card_le_degree_of_subset_roots ha)))

theorem equal_gain (h : amplitude K w 0 = amplitude K v 0) (i : ℕ) :
    Nat.ModEq p (gain 0 w i) (gain 0 v i) := by
  rw [← CharP.natCast_eq_natCast K p, ←amplitude_eval K w 0 _ i (add_zero _),
    ←amplitude_eval K v 0 _ i (add_zero _),h]

theorem gain_test (hp : p.Prime) (hn : net w = net v)
    (he : ∀ i < p, Nat.ModEq p (gain 0 w i) (gain 0 v i)) :
    Tests p 0 w v := by
  intro i hi
  refine ⟨he _ hi,?_⟩
  intro a
  have b : Alive p 0 v i := by
    unfold Alive at *
    rwa [Nat.dvd_iff_mod_eq_zero,← show gain 0 w i % p = gain 0 v i % p from he i hi,
      ← Nat.dvd_iff_mod_eq_zero]
  have h1 := live_target hp a
  have h2 := live_target hp b
  omega

theorem compression (hp : p.Prime) (ht : T ⊆ range p)
    (hn : net w = net v) (hs : falls w = falls v) (hc : falls w ≤ T.card) :
    image K 0 p w = image K 0 p v ↔
      ∀ i ∈ T, Nat.ModEq p (gain 0 w i) (gain 0 v i) := by
  rw [word_tests K p 0 hp.pos (dvd_zero p)]
  exact ⟨fun h i hi => (h i (mem_range.mp (ht hi))).1,fun h =>
    gain_test hp hn (fun i _ => equal_gain K (interpolate K ht hs hc h) i)⟩

end
end WeylWalk
