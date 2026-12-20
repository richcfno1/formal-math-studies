import Lower
import Upper

namespace Balance

open Finset
open scoped Classical
noncomputable section

variable {d : ℕ}

/-- The positive periods p of the contiguous factor with initial position i
and length n, including p=n. -/
def Period (w : Word d) (i n p : ℕ) :=
  0 < p ∧ p ≤ n ∧ ∀ j, j+p < n → w (i+j) = w (i+j+p)

def exponentSet (w : Word d) : Set ℝ :=
  {x | ∃ i n p, IsLeast {p | Period w i n p} p ∧ x = (n : ℝ)/p}

theorem period_iff (w : Word d) (i p r : ℕ) (hp : 0 < p) :
    Period w i (p+r) p ↔ Match w i p r := by
  unfold Period Match
  refine ⟨fun h j hj => ?_,fun h => ⟨hp,by omega,fun j hj => ?_⟩⟩
  · rw [Nat.add_right_comm i p j]
    exact h.2.2 j (by omega)
  · rw [Nat.add_right_comm i j p]
    exact h j (by omega)

theorem ratio_cut {w : Word d} {z : ℝ} : AtMost w z ↔ z ∈ upperBounds (exponentSet w) := by
  constructor
  · intro h x e
    obtain ⟨i,n,p,⟨pe,_⟩,rfl⟩ := e
    change Period w i n p at pe
    have hp := pe.1
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le pe.2.1
    exact (div_le_iff₀ (by positivity : 0 < (p : ℝ))).mpr
      (by push_cast; exact h i p r hp ((period_iff _ _ _ _ hp).mp pe))
  · intro h i p r hp rep
    have e : ∃ j, Period w i (p+r) j := ⟨p,(period_iff _ _ _ _ hp).mpr rep⟩
    let q := Nat.find e
    have best : IsLeast {j | Period w i (p+r) j} q :=
      ⟨Nat.find_spec e, fun _ y => Nat.find_min' e y⟩
    have le : q ≤ p := best.2 ((period_iff _ _ _ _ hp).mpr rep)
    have pos : 0 < q := (Nat.find_spec e).1
    have u : ((p+r : ℕ) : ℝ)/q ≤ z :=
      h (show ((p+r : ℕ) : ℝ)/q ∈ exponentSet w from ⟨i,p+r,q,best,rfl⟩)
    rw [← Nat.cast_add]
    exact (div_le_iff₀ (by positivity : 0 < (p : ℝ))).mp
      (le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast le)) u)

theorem endpoint_lower (d : ℕ) (hd : 11 ≤ d) (w : Word d) (bal : Balanced w) :
    ∃ x ∈ exponentSet w, ((d : ℝ)-1)/(d-2) ≤ x := by
  obtain ⟨i,p,r,hp,m,h⟩ := lower d (by omega) w bal
  have e : ∃ j, Period w i (p+r) j := ⟨p,(period_iff _ _ _ _ hp).mpr m⟩
  let q := Nat.find e
  have best : IsLeast {j | Period w i (p+r) j} q :=
    ⟨Nat.find_spec e,fun _ y => Nat.find_min' e y⟩
  have le : q ≤ p := best.2 ((period_iff _ _ _ _ hp).mpr m)
  have pos : 0 < q := (Nat.find_spec e).1
  refine ⟨_,⟨i,p+r,q,best,rfl⟩,?_⟩
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (show (q : ℝ) ≤ p by exact_mod_cast le))
  have dh : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have l : (p : ℝ) ≤ (d-2:ℕ)*(r:ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega)] at l
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  push_cast at l ⊢
  linarith

theorem endpoint (d : ℕ) (hd : 11 ≤ d) :
    ∃ w : Word d, Balanced w ∧ IsGreatest (exponentSet w) (((d : ℝ)-1)/(d-2)) := by
  obtain ⟨w,bal,upperBound⟩ := upper d hd
  have ub : AtMost w (((d : ℝ)-1)/(d-2)) := by
    intro i p r hp m
    have l : ((d-2:ℕ) : ℝ)*r ≤ p := by exact_mod_cast upperBound i p r hp m
    rw [Nat.cast_sub (by omega)] at l
    have dh : (11 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    push_cast at l
    linarith
  have b := ratio_cut.mp ub
  obtain ⟨x,e,f⟩ := endpoint_lower d hd w bal
  exact ⟨w,bal,le_antisymm (b e) f ▸ e,b⟩

/-- Dvořáková, Pelantová, Opočenská and Shur, TCS 922 (2022), abstract and
final conjecture (Conjecture 25 in their open manuscript). -/
theorem answer : Conjecture := by
  intro d hd
  obtain ⟨w,b,e⟩ := endpoint d hd
  refine ⟨⟨w,b,ratio_cut.mpr e.2⟩,?_⟩
  rintro z ⟨v,a,f⟩
  obtain ⟨x,h,k⟩ := endpoint_lower d hd v a
  exact k.trans (ratio_cut.mp f h)

/-- Any attaining word continues to use every letter in every suffix. -/
theorem all_letters {d : ℕ} (hd : 11 ≤ d) {w : Word d} (bal : Balanced w)
    (ok : AtMost w (((d : ℝ)-1)/(d-2))) (k : ℕ) :
    Function.Surjective (fun j => w (k+j)) := by
  cases d with
  | zero => omega
  | succ d =>
    intro x
    by_contra! bad
    let v : Word d := fun j => Classical.choose (Fin.exists_succAbove_eq (bad j))
    have eq (j : ℕ) : x.succAbove (v j) = w (k+j) :=
      Classical.choose_spec (Fin.exists_succAbove_eq (bad j))
    have count (y : Fin d) (i n : ℕ) :
        num v y i n = num w (x.succAbove y) (k+i) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [num,num,ih,Nat.add_assoc,← eq]
        simp only [Fin.succAbove_right_injective.eq_iff]
    have bv : Balanced v := by
      intro y i j n
      rw [count,count]
      apply bal
    obtain ⟨i,p,r,hp,m,small⟩ := lower d (by omega) v bv
    have rep : Match w (k+i) p r := by
      intro j hj
      rw [Nat.add_assoc, Nat.add_assoc k i p, Nat.add_assoc,← eq,← eq,m j hj]
    have z := ok (k+i) p r hp rep
    have dh : (10 : ℝ) ≤ d := by exact_mod_cast (show 10 ≤ d by omega)
    push_cast at z
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)] at z
    have e : (p : ℝ) ≤ ((d-2:ℕ) : ℝ)*r := by exact_mod_cast small
    rw [Nat.cast_sub (by omega)] at e
    push_cast at e
    have rr : (0 : ℝ) < r := by
      exact_mod_cast (show 0 < r from Nat.pos_of_ne_zero (fun q => by rw [q,mul_zero] at small; omega))
    linarith

theorem full_endpoint (d : ℕ) (hd : 11 ≤ d) :
    ∃ w : Word d, Balanced w ∧ (∀ k : ℕ, Function.Surjective (fun j => w (k+j))) ∧
      IsGreatest (exponentSet w) (((d : ℝ)-1)/(d-2)) := by
  obtain ⟨w,bal,top⟩ := endpoint d hd
  exact ⟨w,bal,all_letters hd bal (ratio_cut.mpr top.2),top⟩

end
end Balance
