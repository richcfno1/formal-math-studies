import Decoder
import Geodesics

namespace DiskMetric

variable {w B C : ℕ} {l k : List ℕ}

theorem capacity_probe (hl : Positive l) : ties l (cap l) = 1 := by
  rw [spectrum, sub_self, ← reversed]
  exact initial (ordered hl).2

theorem past_capacity (hw : cap l < w) : ties l w = 0 := by
  rw [spectrum,negative _ (by omega)]

theorem highest (hl : Positive l) (hk : Positive k)
    (he : ∀ w, 0 < w → ties l w % 3 = ties k w % 3) : cap l = cap k := by
  rcases lt_trichotomy (cap l) (cap k) with h | h | h
  · have := he _ (Nat.zero_le _ |>.trans_lt h)
    rw [capacity_probe hk,past_capacity h] at this
    contradiction
  · exact h
  · have := he _ (Nat.zero_le _ |>.trans_lt h)
    rw [capacity_probe hl,past_capacity h] at this
    contradiction

/-- No disc count or capacity is assumed known in this injectivity theorem. -/
theorem full_inverse (hl : Positive l) (hk : Positive k)
    (he : ∀ w, 0 < w → ties l w % 3 = ties k w % 3) : l = k := by
  have hc := highest hl hk he
  refine recovery hl hk hc (B := cap l) le_rfl (by omega) ?_
  intro d _ hd
  rw [← hc]
  exact he _ (by omega)

/-- A matching impossibility theorem, even for exact counts. -/
theorem collision (hb : 0 < B) (hc : 2*B < C) :
    ∃ l k, Positive l ∧ Positive k ∧ cap l = C ∧ cap k = C ∧ l ≠ k ∧
      (∀ d : ℕ, d < B → ties l (C-d) = ties k (C-d)) ∧
      ties l (C-B) + 2 = ties k (C-B) := by
  let u := C - 2*B
  have hu : 0 < u := by omega
  have ha : cap [C] = C := by simp [cap]
  have hk : cap [u,B] = C := by simp [cap]; omega
  have hs : B < digit u [B] := by simp [digit,cap,hu]
  refine ⟨[C],[u,B],?_,?_,ha,hk,by simp,?_,?_⟩
  · simp [Positive,show 0 < C by omega]
  · simp [Positive,hu,hb]
  · intro d hd
    rw [spectrum,spectrum,ha,hk,show (C:ℤ) - ((C-d:ℕ):ℤ) = d by omega]
    simp only [digits,digit,cap,add_zero]
    rw [before_head _ (by omega),before_head _ (by omega),before_head _ (by omega)]
  · rw [spectrum,spectrum,ha,hk,show (C:ℤ) - ((C-B:ℕ):ℤ) = B by omega]
    simp only [digits,digit,cap,add_zero]
    rw [before_head _ (by omega),before_head _ (by omega),jump hb (by simp [Positive])]

theorem threshold (hb : 0 < B) (hbc : B ≤ C) :
    (∀ l k, Positive l → Positive k → cap l = C → cap k = C → sameTests B l k → l = k)
      ↔ C ≤ 2*B := by
  constructor
  · intro hi
    by_contra h
    obtain ⟨l,k,hl,hk,ha,he,hn,hs,_⟩ := collision hb (lt_of_not_ge h)
    apply hn
    refine hi _ _ hl hk ha he ?_
    intro d _ hd
    rw [ha,he,hs d hd]
  · intro h l k hl hk ha he
    exact recovery hl hk (ha.trans he.symm) (by omega) (by omega)

/-- Count endpoint pairs for which both largest-disc counts occur
among globally optimal legal walks. -/
def doubleOptimal (w : ℕ) (l : List ℕ) (x y : State l) :=
  ∃ c, Optimal (w :: l) (0,x) (1,y) c 1 ∧ Optimal (w :: l) (0,x) (1,y) c 2

open scoped Classical in
noncomputable def observations (l : List ℕ) (w : ℕ) :=
  ∑ x : State l, ∑ y : State l, if doubleOptimal w l x y then 1 else (0 : ℕ)

theorem observed_count (l : List ℕ) (hw : 0 < w) : observations l w = ties l w := by
  unfold observations ties
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have ht : direct w l x y = via w l x y ↔ doubleOptimal w l x y := tie_iff hw x y
  split_ifs <;> simp_all

theorem inverse_observations (hl : Positive l) (hk : Positive k)
    (he : ∀ w, 0 < w → observations l w % 3 = observations k w % 3) : l = k := by
  apply full_inverse hl hk
  intro w hw
  rw [← observed_count l hw,← observed_count k hw]
  exact he w hw

end DiskMetric
