import Separation
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RayMask

abbrev Plan := List (List Channel)

def Separate : Plan → Prop
  | [] => True
  | l::p => (∀ d ∈ l, d ∉ p.flatten) ∧ Separate p

def Good (p : Plan) := Active p.flatten ∧ Separate p
def Hidden (N : ℕ) (p : Plan) (F : Grid) := ∀ l ∈ p, Silent N l F

variable {l k : List Channel} {N : ℕ} {p : Plan} {F : Grid}

theorem active_append (hl : Active l) (hk : Active k) : Active (l++k) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (hl d) (hk d)

theorem sweep_swap (l k : List Channel) (F : Grid) :
    sweep (l++k) F = sweep (k++l) F := by
  rw [sweep_append,sweep_append]
  induction k generalizing F with
  | nil => rfl
  | cons d k ih => rw [sweep,pass,sweep,ih]

theorem silence_append (h : Silent N (l++k) F) : Silent N l F := by
  induction l generalizing F with
  | nil => trivial
  | cons d l ih =>
    rw [List.cons_append,Silent] at h
    exact ⟨h.1,ih h.2⟩

theorem packet_iff (hF : RightBounded F) (hf : Ends N F) (hp : Good p) :
    Hidden N p F ↔ Ends N (sweep p.flatten F) := by
  induction p with
  | nil => exact iff_of_true (by simp [Hidden]) hf
  | cons l p ih =>
    obtain ⟨ha,hs⟩ := hp
    rw [List.flatten_cons] at ha ⊢
    rw [Separate] at hs
    have hl : Active l := fun d hd => ha d (List.mem_append_left _ hd)
    have hk : Active p.flatten := fun d hd => ha d (List.mem_append_right _ hd)
    have ht := ih ⟨hk,hs.2⟩
    constructor
    · intro h
      exact combine hF hf hl hk hs.1 ((readings hf hl).mp (h l List.mem_cons_self))
        (ht.mp (fun a he => h _ (List.mem_cons_of_mem _ he)))
    · intro h a he
      rcases List.mem_cons.mp he with rfl | he
      · exact silence_append ((readings hf ha).mpr h)
      · rw [sweep_swap] at h
        have hx := silence_append ((readings hf (active_append hk hl)).mpr h)
        exact ht.mpr ((readings hf hk).mp hx) a he

/-- Explicit single-stage weighted ray sum, indexed by age. -/
def weighted (d : Channel) (F : Grid) (n : ℕ) (y : ℤ) :=
  ∑ i ∈ Finset.range (n+1), d.2 ^ i * F (n-i) (y-i*d.1)

theorem scan_weighted (d : Channel) (F : Grid) (n : ℕ) (y : ℤ) :
    scan d F n y = weighted d F n y := by
  induction n generalizing y with
  | zero => simp [scan,weighted]
  | succ n ih =>
    rw [scan,ih,weighted,weighted,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ',add_comm]
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,sub_zero]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Nat.succ_sub_succ_eq_sub,Nat.cast_succ,pow_succ']
    rw [show y-(↑i+1)*d.1=y-d.1-↑i*d.1 by ring,mul_assoc]

end RayMask
