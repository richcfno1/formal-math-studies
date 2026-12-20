import Histogram
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

def tri (n : ℕ) := n*(n+1)/2
def rank (q : ℕ) := ((8*q+1).sqrt-1)/2

theorem twice (i : ℕ) : 2*tri i=i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold tri at *
    rw [show (i+1)*(i+1+1)=i*(i+1)+2*(i+1) by ring]
    omega

theorem tri_step (r : ℕ) : tri (r+2)=tri r+(r+1+(r+2)) := by
  have u := twice r
  have v := twice (r+2)
  nlinarith

theorem le_rank : i ≤ rank q ↔ tri i ≤ q := by
  have h : i ≤ rank q ↔ 2*i+1 ≤ (8*q+1).sqrt := by
    have a : 1 ≤ (8*q+1).sqrt := Nat.le_sqrt.mpr (by omega)
    unfold rank
    omega
  rw [h,Nat.le_sqrt]
  have a : (2*i+1)*(2*i+1) = 8*tri i+1 := by nlinarith [twice i]
  omega

theorem cheapest (s : Finset ℕ) (hs : 0 ∉ s) :
    tri s.card ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp [tri]
  | insert a s h ih =>
    have ha : a ∉ s := fun ha => lt_irrefl a (h a ha)
    have b : insert a s ⊆ (range (a+1)).erase 0 := by
      intro x hx
      have ne : x ≠ 0 := fun e => hs (e ▸ hx)
      refine mem_erase.mpr ⟨ne,mem_range.mpr ?_⟩
      rcases mem_insert.mp hx with rfl|hx
      · omega
      · exact Nat.lt_succ_of_lt (h x hx)
    have c := card_le_card b
    rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range,card_insert_of_notMem ha] at c
    rw [card_insert_of_notMem ha,sum_insert ha]
    have d : tri (s.card+1) = tri s.card + (s.card+1) := by
      nlinarith [twice s.card,twice (s.card+1)]
    have e := ih (fun x => hs (mem_insert_of_mem x))
    omega

theorem budget (p : List Pair) (s : Finset ℤ) :
    ∑ x ∈ s, mult p x ≤ p.length := by
  induction p with
  | nil => simp [mult]
  | cons a p h =>
    have e (x : ℤ) : mult (a::p) x = mult p x + if offset a=x then 1 else 0 := by
      simp [mult,List.count_cons]
    simp only [e,sum_add_distrib,sum_ite_eq,List.length_cons]
    split <;> omega

def spectrum (p : List Pair) : Finset ℕ := (p.map offset).toFinset.image (mult p)

theorem cost (p : List Pair) : tri (spectrum p).card ≤ p.length := by
  have a : 0 ∉ spectrum p := by
    simp only [spectrum,mem_image,List.mem_toFinset]
    rintro ⟨x,hx,e⟩
    exact (List.count_pos_iff.mpr hx).ne' e
  exact (cheapest (spectrum p) a).trans
    ((sum_image_le_of_nonneg (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)).trans
      (budget p (p.map offset).toFinset))

theorem upper (p : List Pair) : (weights p).card ≤ rank p.length + 1 := by
  have sub : weights p ⊆ insert (hist p 0)
      ((spectrum p).image fun k => k*2^(p.length-1)) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_erase.mp hw).2
    by_cases h : x=0
    · exact mem_insert.mpr (.inl (by rw [h]))
    exact mem_insert_of_mem (mem_image.mpr ⟨mult p x,mem_image_of_mem _
      ((mem_insert.mp hx).resolve_left h),(away p h).symm⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (le_rank.mpr (cost p))) 1))

end
end Tagiuri
