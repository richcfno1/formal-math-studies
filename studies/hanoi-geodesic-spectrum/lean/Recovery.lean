import Separation

namespace DiskMetric

variable {w B : ℕ} {l k : List ℕ}

theorem weights (h : Positive (w::l)) : 0 < w ∧ Positive l :=
  ⟨h w List.mem_cons_self,fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem capacity_sum (l : List ℕ) : (digits l).sum = cap l := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [digits,List.sum_cons,ih]; rfl

theorem capacity_bound (l : List ℕ) (x : ℕ) (hx : x ∈ digits l) : x ≤ cap l := by
  induction l with
  | nil => simp [digits] at hx
  | cons w l ih =>
    rw [digits] at hx
    rw [cap]
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold digit
      omega
    · have := ih hx
      omega

theorem ordered (hl : Positive l) : Rising (digits l).reverse ∧ Positive (digits l).reverse := by
  induction l with
  | nil => simp [Rising,Positive,digits]
  | cons w l ih =>
    obtain ⟨hw,ht⟩ := weights hl
    obtain ⟨hr,hp⟩ := ih ht
    rw [digits,List.reverse_cons]
    constructor
    · rw [Rising,List.pairwise_append]
      refine ⟨hr,by simp,?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      have := capacity_bound l x (List.mem_reverse.mp hx)
      unfold digit
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hp x hx
      · rw [List.mem_singleton.mp hx]
        unfold digit
        omega

theorem digits_injective (he : digits l = digits k) : l = k := by
  induction l generalizing k with
  | nil => cases k <;> simp_all [digits]
  | cons w l ih =>
    cases k with
    | nil => simp [digits] at he
    | cons v k =>
      rw [digits,digits,List.cons.injEq] at he
      obtain ⟨hd,heq⟩ := he
      rw [ih heq] at hd ⊢
      exact congrArg (fun a => a::k) (Nat.add_right_cancel hd)

/-- The visible digits are in increasing order. At most one digit
can be missing when the retained width covers half the capacity. -/
def restore (C : ℕ) (v : List ℕ) :=
  if v.sum = C then v.reverse else (C-v.sum) :: v.reverse

theorem restore_exact (hl : Positive l) (hc : cap l ≤ 2*B) :
    restore (cap l) (visible B (digits l).reverse) = digits l := by
  cases l with
  | nil => rfl
  | cons w l =>
    have hw := (weights hl).1
    rw [cap] at hc
    have hv : visible B (digits l).reverse = (digits l).reverse := by
      apply List.filter_eq_self.mpr
      intro x hx
      have := capacity_bound l x (List.mem_reverse.mp hx)
      exact decide_eq_true (by omega)
    rw [digits,List.reverse_cons,visible,List.filter_append]
    change restore _ (visible B (digits l).reverse ++ _) = _
    rw [hv]
    by_cases h : digit w l < B
    · simp only [List.filter_cons,h,decide_true,ite_true,List.filter_nil,restore,
        List.sum_append,List.sum_reverse,capacity_sum,List.sum_cons,List.sum_nil,add_zero,
        List.reverse_append,List.reverse_reverse,List.reverse_singleton]
      simp [digit,cap,show cap l + (w+cap l) = w+cap l+cap l by omega]
    · simp [h,restore,capacity_sum,cap]
      unfold digit
      split <;> simp_all

def sameTests (B : ℕ) (l k : List ℕ) :=
  ∀ d : ℕ, 0 < d → d < B → ties l (cap l-d) % 3 = ties k (cap k-d) % 3

theorem distinguish (hl : Positive l) (hk : Positive k) (hlb : B ≤ cap l) (hkb : B ≤ cap k) :
    sameTests B l k ↔ visible B (digits l).reverse = visible B (digits k).reverse := by
  obtain ⟨sl,pl⟩ := ordered hl
  obtain ⟨sk,pk⟩ := ordered hk
  rw [← visible_iff sl sk pl pk]
  unfold sameTests
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hd
  rw [spectrum,spectrum,reversed,reversed,
    show (cap l:ℤ) - ((cap l-d:ℕ):ℤ) = d by omega,
    show (cap k:ℤ) - ((cap k-d:ℕ):ℤ) = d by omega]

theorem recovery (hl : Positive l) (hk : Positive k) (hc : cap l = cap k)
    (hb : B ≤ cap l) (hp : cap l ≤ 2*B) (ht : sameTests B l k) : l = k := by
  have he := (distinguish hl hk hb (by omega)).mp ht
  apply digits_injective
  exact (restore_exact hl hp).symm.trans
    ((congrArg₂ restore hc he).trans (restore_exact hk (by omega)))

end DiskMetric
