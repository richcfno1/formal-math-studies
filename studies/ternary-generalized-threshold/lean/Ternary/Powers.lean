import Ternary.Windows

namespace Ternary

/-- The factor of length n starting at x. -/
def factor (w : Word) (x n : Nat) : List Letter :=
  (List.range n).map (fun i => w (x+i))

theorem length_factor (w : Word) (x n : Nat) : (factor w x n).length = n := by
  simp [factor]

theorem split (w : Word) (x n m : Nat) :
    factor w x (n+m) = factor w x n ++ factor w (x+n) m := by
  simp [factor,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]

theorem pref (w : Word) (x : Nat) {n m : Nat} (hn : n ≤ m) :
    List.IsPrefix (factor w x n) (factor w x m) :=
  ⟨factor w (x+n) (m-n),by rw [← split,Nat.add_sub_of_le hn]⟩

/-- Any period p is permitted. The period block may itself be a power.
    The prefix b may be empty or the entire block. -/
def Repetition (w : Word) (x p n : Nat) : Prop :=
  0 < p ∧ p < n ∧ ∃ (a b : List Letter) (q : Nat),
    a.length = p ∧ List.IsPrefix b a ∧ 0 < q ∧
    factor w x n = (List.replicate q a).flatten ++ b

theorem copies {w : Word} {x p t : Nat} (q : Nat)
    (h : Match w x (x+p) (q*p+t)) :
    factor w x (p+(q*p+t)) =
      (List.replicate (q+1) (factor w x p)).flatten ++ factor w x t := by
  induction q with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add] at h ⊢
    rw [split,List.replicate_succ,List.flatten_cons]
    have eq : factor w (x+p) t = factor w x t :=
      List.map_congr_left (fun i hi => (h i (List.mem_range.mp hi)).symm)
    simp [eq]
  | succ q ih =>
    rw [Nat.succ_mul] at h ⊢
    have eq : factor w (x+p) (q*p+p+t) = factor w x (q*p+p+t) :=
      List.map_congr_left (fun i hi => (h i (List.mem_range.mp hi)).symm)
    have hh := ih (fun i hi => h i (by omega))
    rw [split,eq,show q*p+p+t = p+(q*p+t) by omega,hh,List.replicate_succ (n:=q+1),
        List.flatten_cons,List.append_assoc]

theorem asRepetition {w : Word} {x p r : Nat} (hp : 0 < p) (hr : 0 < r)
    (h : Match w x (x+p) r) : Repetition w x p (p+r) := by
  have hq : r / p * p + r % p = r := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod r p
  refine ⟨hp,by omega,factor w x p,factor w x (r%p),r/p+1,length_factor _ _ _,
    pref w x (Nat.le_of_lt (Nat.mod_lt r hp)),Nat.succ_pos _,?_⟩
  have hh := copies (x:=x) (p:=p) (w:=w) (t:=r%p) (r/p) (by rwa [hq])
  rwa [hq] at hh

/-- Avoid all exponents ≥ num/den, with block length ≥ l. -/
def Free (w : Word) (l num den : Nat) : Prop :=
  ∀ x p n, l ≤ p → Repetition w x p n → den*n < num*p

/-- Avoid all exponents > num/den, with block length ≥ l. -/
def FreePlus (w : Word) (l num den : Nat) : Prop :=
  ∀ x p n, l ≤ p → Repetition w x p n → den*n ≤ num*p

/-- Section 2 of Ilie, Ochem and Shallit, at a proposed rational value.
    In the second case all strictly smaller rational tests above 1 fail. -/
def ThresholdAt (l num den : Nat) : Prop :=
  0 < den ∧ den < num ∧
  (((∃ w, FreePlus w l num den) ∧ ¬ ∃ w, Free w l num den) ∨
   ((∃ w, Free w l num den) ∧ ∀ a b : Nat,
      0 < b → b < a → a*den < num*b → ¬ ∃ w, Free w l a b))

theorem necessary {l num den : Nat} (h : ThresholdAt l num den) :
    ∃ w, FreePlus w l num den := by
  rcases h.2.2 with ⟨h,_⟩ | ⟨⟨w,hw⟩,_⟩
  · exact h
  · exact ⟨w, fun x p n hp hr => Nat.le_of_lt (hw x p n hp hr)⟩

end Ternary
