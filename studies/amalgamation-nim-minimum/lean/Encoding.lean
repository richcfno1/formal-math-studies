import Position
import Mathlib.Tactic.Ring

namespace Amalgamation
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

def code (H : Pos) := (H.map (fun a => (32:ℕ)^a)).sum
def freq (z a : ℕ) := z / 32^a % 32
variable {a b c d z : ℕ} {H J X : Pos}

@[simp] theorem code_cons : code (a ::ₘ X) = 32^a + code X := by simp [code]
theorem split_digit (a : ℕ) (H : Pos) :
    ∃ l h : ℕ, code H = l + 32^a * (H.count a + 32*h) ∧ l*32 ≤ H.card*32^a := by
  induction H using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp [code]⟩
  | cons x H ih =>
    obtain ⟨l,h,e,b⟩ := ih
    rw [code_cons,e,card_cons,add_mul,one_mul,count_cons]
    rcases lt_trichotomy x a with t|rfl|t
    · refine ⟨l+32^x,h,?_,?_⟩
      · rw [ite_eq_right t.ne']; ring
      · rw [add_mul,← pow_succ]
        exact Nat.add_le_add b (Nat.pow_le_pow_right (by decide) t)
    · refine ⟨l,h,?_,b.trans (Nat.le_add_right _ _)⟩
      rw [ite_eq_left rfl]; ring
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
      refine ⟨l,h+32^j,?_,b.trans (Nat.le_add_right _ _)⟩
      rw [ite_eq_right t.ne,pow_add,pow_succ]
      ring

theorem read_count (hc : H.card < 32) (a : ℕ) : freq (code H) a = H.count a := by
  obtain ⟨l,h,e,b⟩ := split_digit a H
  have hp : 0 < (32:ℕ)^a := Nat.pow_pos (by decide)
  have t := b.trans_lt (Nat.mul_lt_mul_of_pos_right hc hp)
  have hl : l<32^a := by omega
  rw [freq,e,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((count_le_card a H).trans_lt hc)]

theorem top_bound (h : a ∈ H) (u : code H < 32^15) : a < 15 := by
  obtain ⟨X,rfl⟩ := exists_cons_of_mem h
  rw [code_cons] at u
  by_contra! e
  have := Nat.pow_le_pow_right (show 0<(32:ℕ) by decide) e
  omega

def key (a b c d : ℕ) := a*32 + b*32^2 + c*32^3 + d*32^4
theorem code_four : code (four a b c d) = key a b c d := by simp [code,four,key]

def cutKey (z a b : ℕ) := z - 32^a + (if b=0 then 0 else 32^b)
def mergeKey (z a b : ℕ) := z - 32^a - 32^b + 32^(a+b)

theorem cut_code : cutKey (code (a ::ₘ X)) a b = code (put b X) := by
  unfold put cutKey
  split <;> simp [Nat.add_comm]
theorem merge_code : mergeKey (code (a ::ₘ b ::ₘ X)) a b = code ((a+b) ::ₘ X) := by
  simp [mergeKey,Nat.add_comm]

def play (z r : ℕ) : Option ℕ :=
  let a := r/64
  let b := r%64
  if 0 < a ∧ 0 < freq z a then
    if b<a then some (cutKey z a b)
    else if 0 < freq (z-32^a) b then some (mergeKey z a b) else none
  else none

theorem play_sound {r : ℕ} (hc : H.card<32) (e : play (code H) r = some z) :
    ∃ J : Pos, Move H J ∧ code J=z := by
  unfold play at e
  dsimp only at e
  split at e
  · rename_i k
    rw [read_count hc,count_pos] at k
    obtain ⟨X,rfl⟩ := exists_cons_of_mem k.2
    split at e
    · rename_i t
      exact ⟨_,.cut t,cut_code.symm.trans (Option.some.inj e)⟩
    split at e
    · rename_i t g
      have hb : 0 < r%64 := by omega
      rw [code_cons,Nat.add_sub_cancel_left,
          read_count (by rw [card_cons] at hc; omega),count_pos] at g
      obtain ⟨Y,rfl⟩ := exists_cons_of_mem g
      exact ⟨_,.merge k.1 hb,merge_code.symm.trans (Option.some.inj e)⟩
    contradiction
  contradiction

def support (z : ℕ) :=
  (List.range 15).filter fun a => decide (0<a ∧ 0<freq z a)
def firsts (z : ℕ) : List ℕ :=
  let s := support z
  s.flatMap fun a => (List.range a).map (cutKey z a) ++
    s.filterMap (fun b => if a≤b ∧ 0<freq (z-32^a) b then some (mergeKey z a b) else none)

theorem mem_support (hc : H.card<32) (u : code H < 32^15)
    (p : 0<a) (m : a ∈ H) : a ∈ support (code H) := by
  simp [support,top_bound m u,p,read_count hc,count_pos,m]

theorem first_merge (hc : (a ::ₘ b ::ₘ X).card<32) (u : code (a ::ₘ b ::ₘ X) < 32^15)
    (p : 0<a) (t : a≤b) : code ((a+b) ::ₘ X) ∈ firsts (code (a ::ₘ b ::ₘ X)) := by
  refine List.mem_flatMap.mpr ⟨a,mem_support hc u p (by simp),List.mem_append.mpr (.inr ?_)⟩
  refine List.mem_filterMap.mpr ⟨b,mem_support hc u (p.trans_le t) (by simp),?_⟩
  have g : 0 < freq (code (a ::ₘ b ::ₘ X) - 32^a) b := by
    rw [code_cons,Nat.add_sub_cancel_left,
        read_count (by rw [card_cons] at hc; omega),count_pos]
    simp
  rw [ite_eq_left (And.intro t g),merge_code]

theorem first_complete (m : Move H J) (hc : H.card<32) (u : code H < 32^15) :
    code J ∈ firsts (code H) := by
  cases m with
  | @cut a b X t =>
    refine List.mem_flatMap.mpr ⟨a,mem_support hc u (by omega) (by simp),
      List.mem_append.mpr (.inl ?_)⟩
    exact List.mem_map.mpr ⟨b,List.mem_range.mpr t,cut_code⟩
  | @merge a b X p q =>
    rcases le_total a b with t|t
    · exact first_merge hc u p t
    rw [cons_swap a b] at hc u ⊢
    rw [Nat.add_comm a b]
    exact first_merge hc u q t

end
end Amalgamation
