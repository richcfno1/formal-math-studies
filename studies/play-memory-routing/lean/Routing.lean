import Contact

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Bank
variable {R : Bank ι}

namespace Tube
variable (T : R.Tube) {p q : ι → ℝ} {i j : ι} {x y : ℝ}

/-- A command list built by resolving an outermost violated band. -/
inductive Program : (ι → ℝ) → List ℝ → Prop
  | stop {s} (h : T.done s) : Program s []
  | rise {s k w} (h : s k < T.l k) (hm : T.first s k)
      (tail : Program (R.step s (T.high k)) w) : Program s (T.high k :: w)
  | fall {s k w} (h : T.u k < s k) (hm : T.first s k)
      (tail : Program (R.step s (T.low k)) w) : Program s (T.low k :: w)

theorem writes {w} (h : T.Program p w) : T.done (R.run p w) := by
  induction h with
  | stop h => exact h
  | rise _ _ _ ih | fall _ _ _ ih => exact ih

theorem produce [Fintype ι] (hp : R.regular p) : ∃ w, T.Program p w ∧
    w.length ≤ Fintype.card ι := by
  classical
  suffices ∀ (B : Finset ι) (q : ι → ℝ), R.regular q → (∀ i, i ∉ B → T.good q i) → (∀ i ∈ B, ∀ j, R.r j < R.r i → j ∈ B) →
      ∃ w, T.Program q w ∧ w.length ≤ B.card from
    this Finset.univ p hp (by simp) (by simp)
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro q hq hB hinit
    by_cases hd : T.done q
    · exact ⟨[],.stop hd,Nat.zero_le _⟩
    rw [T.good_iff] at hd
    push Not at hd
    obtain ⟨i,hi⟩ := hd
    let S := B.filter fun j => ¬ T.good q j
    have hiB : i ∈ B := by_contra fun hn => hi (hB _ hn)
    obtain ⟨k,hk,hmax⟩ := S.exists_max_image R.r
      ⟨i,Finset.mem_filter.mpr ⟨hiB,hi⟩⟩
    obtain ⟨hkB,hk'⟩ := Finset.mem_filter.mp hk
    have hm : T.first q k := by
      intro j hj
      by_contra hn
      have hjB : j ∈ B := by_contra fun he => hn (hB j he)
      exact hj.not_ge (hmax j (Finset.mem_filter.mpr ⟨hjB,hn⟩))
    let C := B.filter fun j => R.r j < R.r k
    have hc : C ⊂ B := ⟨Finset.filter_subset _ _,fun h =>
      lt_irrefl _ (Finset.mem_filter.mp (h hkB)).2⟩
    have hl := Finset.card_lt_card hc
    have small : ∀ i ∈ C, ∀ j, R.r j < R.r i → j ∈ C := by
      intro i hi j hj
      obtain ⟨hiB,hr⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hinit _ hiB _ hj,hj.trans hr⟩
    have outer (j : ι) (hj : j ∉ C) : R.r k ≤ R.r j :=
      le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨hinit _ hkB _ h,h⟩)
    unfold good at hk'
    by_cases h : q k < T.l k
    · have ha (j : ι) (hj : j ∉ C) : T.good (R.step q (T.high k)) j := by
        exact T.outer_up hq h hm (outer _ hj)
      obtain ⟨w,hw,hw'⟩ := ih C hc _ (R.step_regular hq _) ha small
      exact ⟨_,.rise h hm hw,by simp; omega⟩
    · have h' : T.u k < q k := lt_of_not_ge fun e => hk' ⟨le_of_not_gt h,e⟩
      have ha (j : ι) (hj : j ∉ C) : T.good (R.step q (T.low k)) j := by
        exact T.outer_down hq h' hm (outer _ hj)
      obtain ⟨w,hw,hw'⟩ := ih C hc _ (R.step_regular hq _) ha small
      exact ⟨_,.fall h' hm hw,by simp; omega⟩

end Tube
end Bank
end Memory
