import Construction

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

theorem central (p : List Pair) (h : 0 < p.length) :
    hist p 0 = (p.length + mult p 0) * 2^(p.length-1) := by
  have e := formula p 0
  rw [ite_eq_left rfl,show 2^p.length = 2^(p.length-1)*2 by
    rw [←pow_succ,Nat.sub_add_cancel h],←mul_assoc] at e
  omega

theorem enough (h : Covers p r) (hr : r < p.length) :
    r+1 ≤ (weights p).card := by
  let a := 2^(p.length-1)
  let g (k : ℕ) := (k+1)*a
  have a0 : 0 < a := Nat.pow_pos (by decide)
  have inc : Function.Injective g := by
    intro i j e
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right a0 e)
  have sub : (range r).image g ⊆ weights p := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,e⟩ := h (k+1) (Nat.succ_pos _) (mem_range.mp hk)
    exact (mem_weights p _).mpr ⟨(Nat.mul_pos (Nat.succ_pos k) a0).ne',
      x,by rw [away p hx,e]⟩
  have ctr := central p (by omega)
  have big : hist p 0 ∉ (range r).image g := by
    intro t
    obtain ⟨k,hk,e⟩ := mem_image.mp t
    rw [ctr] at e
    have := Nat.eq_of_mul_eq_mul_right a0 e
    have := mem_range.mp hk
    omega
  have z : hist p 0 ∈ weights p := by
    apply (mem_weights p _).mpr
    exact ⟨by rw [ctr]; exact (Nat.mul_pos (by omega) a0).ne',0,rfl⟩
  have b := card_le_card (insert_subset z sub)
  rwa [card_insert_of_notMem big,card_image_of_injective _ inc,card_range] at b

def complete (r q : ℕ) := stages (r-2) ++ strip (tri r) (tri r) (q-tri r)

theorem completion (hr : 2 ≤ r) (h : tri r ≤ q) :
    Cross (complete r q) 0 q ∧ Covers (complete r q) r := by
  have hh := stages_model (r-2)
  rw [Nat.sub_add_cancel hr] at hh
  refine ⟨?_,?_⟩
  · have e := merge hh.1 (padding (0+tri r) (q-tri r))
    rw [zero_add,Nat.add_sub_of_le h] at e
    exact e
  · intro i a b
    obtain ⟨x,hx,e⟩ := hh.2.1 i a b
    refine ⟨x,hx,?_⟩
    rw [complete,mult_append,e,strip_mult]
    split <;> omega

def design (q : ℕ) : List Pair :=
  if q ≤ 1 then strip 0 0 q
  else if q=2 then turn 0 1 1
  else complete (rank q) q

theorem design_cross (q : ℕ) : Cross (design q) 0 q := by
  unfold design
  split
  · exact padding _ _
  split
  · subst q; exact turn_cross 0 1 1
  · exact (completion (le_rank.mpr (by change 3 ≤ q; omega)) (le_rank.mp le_rfl)).1

theorem full_design (q : ℕ) : Full (design q) q := full_of_cross (design_cross q)

theorem covers_design (hq : 2 ≤ q) : Covers (design q) (rank q) := by
  unfold design
  rw [ite_eq_right (by omega)]
  split
  · subst q
    intro i a b
    have t := le_rank.mp b
    have f := twice i
    have u : i ≤ 1 := by nlinarith
    obtain rfl : i=1 := by omega
    exact ⟨1,by decide,by decide⟩
  · exact (completion (le_rank.mpr (by change 3 ≤ q; omega)) (le_rank.mp le_rfl)).2

theorem rank_lt (h : 2 ≤ q) : rank q < q := by
  by_contra! e
  have b := le_rank.mp e
  nlinarith [twice q]

theorem optimal (hq : 2 ≤ q) : (weights (design q)).card = rank q + 1 := by
  have e := length_full (full_design q)
  have u := upper (design q)
  rw [e] at u
  exact le_antisymm u (enough (covers_design hq) (by rw [e]; exact rank_lt hq))

end
end Tagiuri
