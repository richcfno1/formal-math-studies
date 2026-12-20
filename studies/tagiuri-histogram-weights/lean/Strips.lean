import Match

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

def strip (a b : ℕ) : ℕ → List Pair
| 0 => []
| n+1 => ((a:ℤ)+1,-((b:ℤ)+1)) :: strip (a+1) (b+1) n

theorem pieces (a b n : ℕ) :
    (strip a b n).map Prod.fst=seg a n ∧ (strip a b n).map Prod.snd=neg b n := by
  induction n generalizing a b with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,y⟩ := ih (a+1) (b+1)
    simp only [strip,List.map_cons,x,y,neg,seg,List.range'_succ,Nat.cast_add,Nat.cast_one,
      and_self]

theorem strip_mult (a b n : ℕ) (x : ℤ) :
    mult (strip a b n) x = if (a:ℤ)-b=x then n else 0 := by
  induction n generalizing a b with
  | zero => simp [strip,mult]
  | succ n ih =>
    have e : offset ((a:ℤ)+1,-((b:ℤ)+1))=(a:ℤ)-b := by unfold offset; ring
    have f := ih (a+1) (b+1)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,show (a:ℤ)+1-((b:ℤ)+1)=a-b by omega] at f
    unfold mult at *
    simp only [strip,List.map_cons,List.count_cons,beq_iff_eq,e,f]
    split <;> simp

def turn (b i j : ℕ) := strip b (b+j) i ++ strip (b+i) b j

theorem turn_cross (b i j : ℕ) : Cross (turn b i j) b (i+j) := by
  obtain ⟨a,c⟩ := pieces b (b+j) i
  obtain ⟨d,e⟩ := pieces (b+i) b j
  unfold Cross turn
  rw [List.map_append,List.map_append,a,c,d,e,seg_add,add_comm i j,neg_add]
  exact ⟨List.Perm.refl _,List.perm_append_comm⟩

theorem turn_mult (b i j : ℕ) (x : ℤ) :
    mult (turn b i j) x = (if -(j:ℤ)=x then i else 0) + (if (i:ℤ)=x then j else 0) := by
  rw [turn,mult_append,strip_mult,strip_mult,Nat.cast_add,Nat.cast_add,
    show (b:ℤ)-(b+j)=-(j:ℤ) by omega,show (b:ℤ)+i-b=i by omega]

theorem padding (b n : ℕ) : Cross (strip b b n) b n :=
  ⟨(pieces b b n).1 ▸ List.Perm.refl _, (pieces b b n).2 ▸ List.Perm.refl _⟩

end
end Tagiuri
