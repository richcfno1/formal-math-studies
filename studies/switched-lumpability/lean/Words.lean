import Five

noncomputable section
namespace Lump
open Finset

/-- A quartet mean, a singleton value and a coefficient along the hidden direction. -/
abbrev Coeff := ℝ × ℝ × ℝ

def lift (z : Vec) (v : Coeff) (i : Site) :=
  if i = 4 then v.2.1 else v.1 + v.2.2 * hide z i

def evolve (r k : ℝ) (b : Bool) (v : Coeff) : Coeff :=
  if b then (v.2.1/5, v.2.1/5, -4*r*v.2.1)
  else (4*v.1/5 + 2*r*v.2.2*k, 4*v.1/5 - 8*r*v.2.2*k, 4*r*v.1)

def first (xs : Trace) : ℝ := match xs with
  | [] => 0
  | (s,_)::_ => s

def weights (r : ℝ) (p : ℝ → ℝ → ℝ) : Trace → Coeff
  | [] => (1,1,0)
  | (s,b)::xs => evolve r (p s (first xs)) b (weights r p xs)

variable {r : ℝ} {x y : Vec} (h : Interior r x y)

theorem apply_mask (s : ℝ) (b : Bool) (z : Vec) (v : Coeff) (i : Site) :
    (∑ j, kernel (model h) s i j * gate (model h) b j * lift z v j) =
    lift (pairVec s x y) (evolve r (dot (pairVec (-s) x y) z) b v) i := by
  simp_rw [switched]
  cases b <;> by_cases hi : i = 4 <;>
    norm_num [Site, Fin.sum_univ_succ, gate, model, mark, entry, perturb, lift,
      hide, shape, evolve, dot, hi] <;> ring

theorem prediction (xs : Trace) (i : Site) :
    predict (model h) xs i =
      lift (pairVec (first xs) x y) (weights r (profile x y) xs) i := by
  induction xs generalizing i with
  | nil => simp [predict, lift, weights]
  | cons a xs ih =>
    obtain ⟨s,b⟩ := a
    rw [predict, weights, show first ((s,b)::xs) = s by rfl]
    simp_rw [ih]
    rw [apply_mask, dot_blend]
    rfl

theorem output (b : Bool) (xs : Trace) :
    word (model h) b xs = if b then (weights r (profile x y) xs).2.1 / 5 else
      4 * (weights r (profile x y) xs).1 / 5 := by
  unfold word
  simp_rw [prediction]
  cases b <;> norm_num [Site, Fin.sum_univ_succ, model, gate, mark, lift, hide] <;> ring

theorem weights_eq {R : ℝ → ℝ → Prop} {p q : ℝ → ℝ → ℝ}
    (hp : ∀ s t, Can R s t → p s t = q s t) (xs : Trace) (hl : legal R xs) :
    weights r p xs = weights r q xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨s,b⟩ := a
    cases l with
    | nil => cases b <;> simp [weights, evolve]
    | cons d l =>
      obtain ⟨t,c⟩ := d
      rw [legal] at hl
      rw [weights, weights.eq_2 r q, ih hl.2, first, hp _ _ hl.1]

theorem all_words {R : ℝ → ℝ → Prop} {z w : Vec} (g : Interior r z w)
    (hp : ∀ s t, Can R s t → profile x y s t = profile z w s t) :
    Indistinguishable (model h) (model g) R := by
  intro b xs hl
  rw [output, output, weights_eq hp xs hl]

end Lump
