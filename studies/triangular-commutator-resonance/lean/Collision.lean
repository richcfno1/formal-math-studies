import Incidence

noncomputable section
namespace Pinned
open Module LinearMap
variable {I F : Type*} [Field F] [Fintype I] [PartialOrder I]
variable {A B Z : Matrix I I F} {a b : I → F} {i j : I}

theorem support_below (ha : Upper A) {v : I → F} (h : ∀ k, ¬ k ≤ j → v k = 0)
    (hi : ¬ i ≤ j) : A.mulVecLin v i = 0 := by
  change (∑ k, A i k * v k) = _
  apply Finset.sum_eq_zero
  intro k _
  by_cases ht : i ≤ k
  · rw [h k (fun g => hi (ht.trans g)),mul_zero]
  rw [ha _ _ ht,zero_mul]

/-- Back substitution in a matrix choosing one of the two rows in each
open-interval position. Everywhere else we prescribe the coordinate. -/
theorem lift_last (ha : Upper A) (hb : Upper B) (i j : I)
    (hg : ∀ k, i < k → k < j → A k k ≠ 0 ∨ B k k ≠ 0) :
    ∃ v : I → F, v j = 1 ∧ (∀ k, ¬ k ≤ j → v k = 0) ∧
      ∀ k, i < k → k < j → (A k k ≠ 0 ∧ A.mulVecLin v k = 0) ∨
        (B k k ≠ 0 ∧ B.mulVecLin v k = 0) := by
  classical
  let T : Matrix I I F := Matrix.of fun k l =>
    if i < k ∧ k < j then (if A k k = 0 then B k l else A k l)
    else if k = l then 1 else 0
  have ht : Upper T := by
    intro k l hk
    have hn : k ≠ l := fun h => hk h.le
    simp [T,ha _ _ hk,hb _ _ hk,hn]
  have hd (k) : T k k ≠ 0 := by
    simp only [T,Matrix.of_apply,ite_true]
    split
    next h =>
      split
      next hh => exact (hg k h.1 h.2).resolve_left (not_not.mpr hh)
      next hh => exact hh
    exact one_ne_zero
  obtain ⟨v,hv⟩ := triangular_inverse ht hd (fun k => if k = j then 1 else 0)
  have ho (k) (h : ¬ (i < k ∧ k < j)) : v k = if k = j then 1 else 0 := by
    have he : (∑ l, T k l * v l) = if k = j then 1 else 0 := congrFun hv k
    simpa [T,h] using he
  refine ⟨v,by simpa using ho j (by simp),?_,?_⟩
  · intro k h
    have h₁ : k ≠ j := fun hg' => h hg'.le
    simpa [h₁] using ho k (fun hh => h hh.2.le)
  · intro k hi hj
    have he : (∑ l, T k l * v l) = if k = j then 1 else 0 := congrFun hv k
    by_cases h : A k k = 0
    · right
      refine ⟨(hg k hi hj).resolve_left (not_not.mpr h),?_⟩
      change (∑ l, B k l * v l) = 0
      simpa [T,h,hi,hj,hj.ne] using he
    left
    refine ⟨h,?_⟩
    change (∑ l, A k l * v l) = 0
    simpa [T,h,hi,hj,hj.ne] using he

theorem collision (ha : Upper A) (hb : Upper B)
    (hai : A i i = 0) (hbi : B i i = 0) (haj : A j j = 0) (hbj : B j j = 0)
    (hg : ∀ k, i < k → k < j → A k k ≠ 0 ∨ B k k ≠ 0)
    [DecidableEq I] (he : A*B-B*A = Matrix.single i j 1) : False := by
  classical
  obtain ⟨v,hv,hs,hh⟩ := lift_last ha hb i j hg
  let p := A.mulVecLin v
  let q := B.mulVecLin v
  have hc (k) : A.mulVecLin q k - B.mulVecLin p k = if i = k then 1 else 0 := by
    have e := congrFun (DFunLike.congr_fun (bracket_matrix A B) v) k
    rw [he] at e
    refine e.trans ?_
    change (∑ l, (Matrix.single i j (1 : F)) k l * v l) = _
    by_cases h : i = k <;> simp [Matrix.single_apply,h,hv]
  have hp : ∀ k, i < k → p k = 0 ∧ q k = 0 := by
    by_contra hn
    have hex : (Finset.univ.filter fun k => i < k ∧ ¬(p k = 0 ∧ q k = 0)).Nonempty := by
      obtain ⟨k,hk⟩ := not_forall.mp hn
      obtain ⟨hk',h₁⟩ := not_imp.mp hk
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk',h₁⟩⟩
    obtain ⟨k,hk,hm⟩ := Finset.exists_maximal hex
    obtain ⟨hi,h₁⟩ := (Finset.mem_filter.mp hk).2
    have hm' (l : I) (hl : k < l) : p l = 0 ∧ q l = 0 := by
      by_contra h
      exact hl.not_ge (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans hl,h⟩) hl.le)
    apply h₁
    by_cases hkj : k ≤ j
    · rcases hkj.eq_or_lt with rfl|hj
      · have h₀ (l) (h : k < l) : v l = 0 := hs l h.not_ge
        exact ⟨(diagonal_action ha v h₀).trans (by rw [haj,zero_mul]),
          (diagonal_action hb v h₀).trans (by rw [hbj,zero_mul])⟩
      have eq := hc k
      rw [diagonal_action ha q (fun l hl => (hm' l hl).2),
        diagonal_action hb p (fun l hl => (hm' l hl).1),ite_eq_right hi.ne] at eq
      rcases hh k hi hj with ⟨hn',hz⟩ | ⟨hn',hz⟩
      · change p k = 0 at hz
        rw [hz,mul_zero,sub_zero] at eq
        exact ⟨hz,(mul_eq_zero.mp eq).resolve_left hn'⟩
      · change q k = 0 at hz
        rw [hz,mul_zero,zero_sub,neg_eq_zero] at eq
        exact ⟨(mul_eq_zero.mp eq).resolve_left hn',hz⟩
    exact ⟨support_below ha hs hkj,support_below hb hs hkj⟩
  have eq := hc i
  rw [diagonal_action ha q (fun l hl => (hp l hl).2),diagonal_action hb p
    (fun l hl => (hp l hl).1),hai,hbi,zero_mul,zero_mul,sub_self,ite_eq_left (rfl : i = i)] at eq
  exact zero_ne_one eq

omit [PartialOrder I] in
theorem matrix_shift [DecidableEq I] (A B : Matrix I I F) (r s : F) :
    (A-r • (1 : Matrix I I F)) * (B-s • (1 : Matrix I I F)) -
    (B-s • (1 : Matrix I I F)) * (A-r • (1 : Matrix I I F)) = A*B-B*A := by
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_smul,mul_comm s r]
  abel

omit [Fintype I] in
theorem shift_diag [DecidableEq I] (ha : Diag a A) (r : F) :
    Diag (fun i => a i - r) (A-r • (1 : Matrix I I F)) := by
  constructor
  · intro k l h
    have hn : k ≠ l := fun g => h g.le
    simp [ha.1 k l h,hn]
  intro k
  simp [ha.2]

theorem onto_separate (h : Onto a b) : Separate a b := by
  classical
  intro u j hu
  by_contra hc
  push Not at hc
  have hn : (Finset.univ.filter (fun k => k < j ∧ a k = a j ∧ b k = b j)).Nonempty :=
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hc⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_maximal hn
  obtain ⟨hij,h1,h2⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨X,Y,hx,hy,he⟩ := h (Matrix.single i j 1) (by
    intro k l hkl
    rw [Matrix.single_apply,ite_eq_right]
    rintro ⟨rfl,rfl⟩
    contradiction)
  obtain ⟨ha,ea⟩ := shift_diag hx (a j)
  obtain ⟨hb,eb⟩ := shift_diag hy (b j)
  dsimp only at ea eb
  refine collision ha hb (i := i) (j := j) (by rw [ea,h1,sub_self]) (by rw [eb,h2,sub_self])
    (by rw [ea,sub_self]) (by rw [eb,sub_self]) ?_ ((matrix_shift ..).trans he)
  intro k hk hkj
  rw [ea,eb]
  by_contra hh
  push Not at hh
  exact hk.not_ge (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkj,
    sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2⟩) hk.le)

end Pinned
