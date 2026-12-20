import Tiles
namespace Nonchalant
open List
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
theorem leech_code : Coding leech id (fun _ => 7) (fun _ => 7) :=
  checked _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pattern_code : Coding pattern id (fun _ => 3) (fun _ => 3) :=
  checked _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem leech_free {w : Word} (s : SF w) : SF (w.flatMap leech) :=
  substitution leech_code (by decide +kernel) s

theorem pattern_free {w : Word} (s : SF w) : SF (w.flatMap pattern) :=
  substitution pattern_code (by decide +kernel) s

theorem leech_length (w : Word) : (w.flatMap leech).length=13*w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have g : ∀ i, (leech i).length=13 := by decide
    rw [flatMap_cons,length_append,g,ih,length_cons]
    omega

theorem source (m : Nat) : ∃ w : Word, w.length=m ∧ SF w := by
  induction m with
  | zero =>
    refine ⟨[],rfl,?_⟩
    exact (free_spec _).mp (by decide)
  | succ m ih =>
    by_cases z : m=0
    · subst m
      exact ⟨[0],rfl,(free_spec _).mp (by decide)⟩
    obtain ⟨w,l,s⟩ := ih
    refine ⟨_,?_,(leech_free s).part (take_prefix (m+1) _).isInfix⟩
    rw [length_take,leech_length]
    omega
end Nonchalant
