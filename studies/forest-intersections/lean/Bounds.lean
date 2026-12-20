import Model

/-! # Family size and component size -/

namespace ForestMeet
open Finset
noncomputable section
variable {ι : Type} [DecidableEq ι]

theorem n_pos {A : Model ι} (h : Valid A) : 0 < A.n := by
  induction h with
  | leaf s => exact Nat.zero_lt_one
  | prod _ _ _ a b => exact Nat.mul_pos a b
  | root => exact Nat.succ_pos _

theorem scale_le {A : Model ι} (h : Valid A) : A.scale ≤ A.n := by
  induction h with
  | leaf => exact le_rfl
  | root => exact le_rfl
  | @prod A B ha hb _ a b =>
    change max A.scale B.scale ≤ A.n * B.n
    exact max_le (a.trans (Nat.le_mul_of_pos_right _ (n_pos hb)))
      (b.trans (Nat.le_mul_of_pos_left _ (n_pos ha)))

theorem parallel_swap (A B : Model ι) : parallel A B = parallel B A := by
  have he : (A.rows.biUnion (fun x => B.rows.image (fun y => x ∪ y))) =
      (B.rows.biUnion (fun x => A.rows.image (fun y => x ∪ y))) := by
    ext z
    simp only [mem_biUnion, mem_image]
    constructor <;> rintro ⟨x,hx,y,hy,rfl⟩ <;> exact ⟨y,hy,x,hx,union_comm y x⟩
  unfold parallel
  rw [he, union_comm A.top, Nat.mul_comm, max_comm]
  congr 1 <;> funext i <;> apply add_comm

theorem scale_small {A : Model ι} (h : Valid A) (hle : A.scale < 2) : A.n = 1 := by
  induction h with
  | leaf => rfl
  | @prod A B _ _ _ ihA ihB =>
    change max A.scale B.scale < 2 at hle
    change A.n * B.n = 1
    rw [ihA (max_lt_iff.mp hle).1, ihB (max_lt_iff.mp hle).2, one_mul]
  | @root A i ha _ _ =>
    change A.n+1 < 2 at hle
    have := n_pos ha
    omega

end
end ForestMeet
