import Basis

namespace Tagiuri
noncomputable section
open Finset
variable {q r i j : ℕ} {p t : List (ℤ × ℤ)} {x : ℤ}

def hist (p : List Pair) (x : ℤ) : ℕ :=
  ((expand p).map (fun v => v.1.count x)).sum

def mult (p : List Pair) (x : ℤ) := (p.map offset).count x

def weights (p : List Pair) : Finset ℕ :=
  ((insert 0 (p.map offset).toFinset).image (hist p)).erase 0

theorem terms (p : List Pair) : (expand p).length=2^p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [expand,ih,pow_succ,mul_two]

theorem one_more (p : List Pair) (a : Pair) (x : ℤ) :
    hist (a::p) x = 2*hist p x + ((if x=0 then 1 else 0) +
      (if offset a=x then 1 else 0))*2^p.length := by
  have aux (l : List Term) :
      (l.map ((fun v : Term => v.1.count x) ∘ left a)).sum =
        (l.map (fun v => v.1.count x)).sum +
        ((if x=0 then 1 else 0) + (if offset a=x then 1 else 0))*l.length := by
    induction l with
    | nil => simp
    | cons v l h =>
      simp only [List.map_cons,List.sum_cons,h,Function.comp_apply,left,List.count_cons,
        beq_iff_eq,List.length_cons,mul_add,mul_one,show (0:ℤ)=x ↔ x=0 from eq_comm]
      omega
  unfold hist
  rw [expand,List.map_append,List.sum_append,List.map_map,List.map_map,aux,terms]
  change _ + ((expand p).map (fun v => v.1.count x)).sum = _
  omega

theorem formula (p : List Pair) (x : ℤ) :
    2 * hist p x = ((if x=0 then p.length else 0) + mult p x) * 2^p.length := by
  induction p with
  | nil => simp [hist,mult,expand]
  | cons a p h =>
    rw [one_more,List.length_cons,pow_succ]
    have e : mult (a::p) x = mult p x + if offset a=x then 1 else 0 := by
      simp [mult,List.count_cons]
    rw [e,h]
    split <;> ring

theorem away (p : List Pair) (hx : x ≠ 0) :
    hist p x = mult p x * 2^(p.length-1) := by
  cases p with
  | nil => simp [hist,mult,expand]
  | cons a p =>
    have e := formula (a::p) x
    rw [ite_eq_right hx,zero_add,List.length_cons,pow_succ,←mul_assoc] at e
    rw [List.length_cons,Nat.add_sub_cancel]
    omega

theorem mem_weights (p : List Pair) (i : ℕ) :
    i ∈ weights p ↔ i ≠ 0 ∧ ∃ x : ℤ, hist p x = i := by
  simp only [weights,mem_erase,mem_image,mem_insert,List.mem_toFinset]
  refine and_congr_right fun hi => ⟨fun ⟨x,_,e⟩ => ⟨x,e⟩,?_⟩
  rintro ⟨x,e⟩
  refine ⟨x,?_,e⟩
  by_cases hx : x=0
  · exact .inl hx
  right
  by_contra h
  rw [away p hx,mult,List.count_eq_zero_of_not_mem h,zero_mul] at e
  exact hi e.symm

theorem mult_append (p t : List Pair) (x : ℤ) :
    mult (p++t) x = mult p x + mult t x := by simp [mult]

end
end Tagiuri
