import Deletion

/-! Split each reduced atom conditionally on its count. The split
restores the desired tails exactly, including zero-mass levels. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}

def augment (P : Expect) (i : ℕ) (w : VectorR) : Expect :=
  fun f => P (fun S => w S.card * f (insert i S) + (1-w S.card) * f S)

theorem Law.augment_law (h : Law A P) (i : ℕ) (w : VectorR) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    Law (insert i A) (Risk.augment P i w) := by
  induction h with
  | @point S hs =>
    exact Law.mix (Law.point (insert_subset_insert i hs))
      (Law.point (hs.trans (subset_insert i A))) (hw S.card).1 (hw S.card).2
  | mix _ _ ht ht' hp hq => exact Law.mix hp hq ht ht'

theorem Law.augment_margin (h : Law A P) (w : VectorR) (hij : j ≠ i) :
    margin (augment P i w) j = margin P j := by
  apply h.congr
  intro S _
  dsimp only
  simp only [mem_insert,or_iff_right hij]
  ring

theorem Law.augment_tail (h : Law A P) (hi : i ∉ A) (w : VectorR)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (j : ℕ) :
    Risk.tail (calls (augment P i w)) j =
      Risk.tail (calls P) j + w j * Risk.atom (calls P) j := by
  rw [(h.augment_law i w hw).tail,h.tail,h.atom,← h.mul,← h.add]
  apply h.congr
  intro S hs
  dsimp only
  rw [card_insert_of_notMem (show i ∉ S from fun hS => hi (hs hS))]
  by_cases hh : S.card = j
  · simp [hh]
  split_ifs <;> first | ring1 | omega

theorem restore_call (h : Law A P) (g : Valid (insert i A) p C)
    (hi : i ∉ A) (he : calls P = dropCall C (p i)) :
    ∃ Q, Law (insert i A) Q ∧ calls Q = C ∧ ∀ j ∈ A, margin Q j = margin P j := by
  let w := fun j => share C (p i) j / atom (calls P) j
  have hw (j : ℕ) : (0 ≤ w j ∧ w j ≤ 1) ∧ w j*atom (calls P) j = share C (p i) j := by
    have hu : share C (p i) j ≤ atom (calls P) j := by rw [he]; exact share_fits g _ _
    have hl := share_nn g (p i) j
    dsimp only [w]
    rcases (hl.trans hu).eq_or_lt with hz|hz
    · rw [← hz,le_antisymm (hu.trans hz.ge) hl]; norm_num
    exact ⟨⟨div_nonneg hl hz.le,(div_le_one hz).mpr hu⟩,div_mul_cancel₀ _ hz.ne'⟩
  have hq := h.augment_law i w (fun j => (hw j).1)
  refine ⟨_,hq,?_,fun j hj => h.augment_margin w (fun hj' => hi (hj' ▸ hj))⟩
  let Q := augment P i w
  have hv := hq.valid (p := margin Q) (fun _ _ => rfl)
  have ht (j : ℕ) : tail (calls Q) j = tail C j := by
    rw [show Q = augment P i w from rfl,h.augment_tail hi w (fun j => (hw j).1),(hw j).2,he,share_eq]
    ring
  funext j
  change calls Q j = C j
  let N := (insert i A).card + j
  have hN : (insert i A).card ≤ N := Nat.le_add_right _ _
  have eq (k : ℕ) : calls Q k - C k = calls Q 0 - C 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h₁ := ht k
      unfold tail at h₁
      linarith
  have h₂ := eq N
  rw [hv.ends N hN,g.ends N hN] at h₂
  linarith [eq j]

theorem realize (h : Valid A p C) : Realizes A p C := by
  induction A using Finset.induction_on generalizing C with
  | empty =>
    refine ⟨_,Law.point (empty_subset ∅),by simp,?_⟩
    funext j
    rw [h.ends j (by simp)]
    exact hinge_end (by simp)
  | @insert i A hi ih =>
    obtain ⟨P,hP,hp,he⟩ := ih (h.drop hi)
    obtain ⟨Q,hQ,hq,h'⟩ := restore_call hP h hi he
    have hrest (j : ℕ) (hj : j ∈ A) := (h' j hj).trans (hp j hj)
    refine ⟨Q,hQ,?_,hq⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have hx := (hQ.valid (p := margin Q) (fun _ _ => rfl)).mean
      rw [hq,h.mean,sum_insert hi,sum_insert hi,sum_congr (s₁ := A) rfl hrest] at hx
      exact (add_right_cancel hx).symm
    · exact hrest _ hj

theorem realization_iff : Realizes A p C ↔ Valid A p C := by
  refine ⟨?_,realize⟩
  rintro ⟨P,h,hp,rfl⟩
  exact h.valid hp

end Risk
