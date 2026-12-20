import Support

noncomputable section
namespace ConeCount
open Finset

variable {e f : Edge} {l t : Chain} {x y : ℕ} {p : ℕ → ℕ}

def Corner (p : ℕ → ℕ) (e : Edge) :=
  Valid e ∧ p 0 = e.2 + p e.1 ∧
  (∀ i, p 0 * e.1 ≤ p i * e.1 + i*e.2) ∧
  (∀ i, e.1 < i → p 0 * e.1 < p i * e.1 + i*e.2)

theorem Corner.unique (a : Corner p e) (b : Corner p f) : e = f := by
  obtain ⟨u,j,g,h⟩ := a
  obtain ⟨v,k,t,s⟩ := b
  have i : e.2*f.1 ≤ f.2*e.1 := by have z := t e.1; rw [j] at z; nlinarith
  have w : f.2*e.1 ≤ e.2*f.1 := by have z := g f.1; rw [k] at z; nlinarith
  have q : e.1 = f.1 := by
    rcases lt_trichotomy e.1 f.1 with r|r|r
    · have z := h f.1 r
      rw [k] at z
      nlinarith
    · exact r
    have z := s e.1 r
    rw [j] at z
    nlinarith
  rw [q] at j
  exact Prod.ext q (by omega)

theorem below (g : Good t) (a : Valid e) (h : ∀ f ∈ t, slope f < slope e)
    (b : 0 < x) : height t*e.1 < path t x*e.1 + x*e.2 := by
  induction t generalizing x with
  | nil => simpa [height,path] using Nat.mul_pos b a.2
  | cons f l ih =>
    obtain ⟨v,u,_⟩ := good_cons.mp g
    rw [List.forall_mem_cons] at h
    have s := (slope_lt a v).mp h.1
    rw [height,path]
    split
    · rename_i z
      have w := Nat.mul_le_mul_right e.1 (rise_bounds v z.le).1
      have y := Nat.mul_lt_mul_of_pos_left s b
      apply lt_of_mul_lt_mul_right _ v.1.le
      nlinarith
    rename_i z
    have q : height l*e.1 ≤ path l (x-f.1)*e.1 + (x-f.1)*e.2 := by
      by_cases m : f.1 = x
      · rw [m,Nat.sub_self,path_zero u]
        simp
      exact (ih u h.2 (by omega)).le
    have w : (x-f.1)*e.2 + f.1*e.2 = x*e.2 := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
    nlinarith

theorem corner_path (g : Good (e::t)) : Corner (path (e::t)) e := by
  obtain ⟨a,b,h⟩ := good_cons.mp g
  have z : path (e::t) e.1 = height t := by rw [path,ite_eq_right (by omega),Nat.sub_self,path_zero b]
  have w (i : ℕ) (hi : e.1 < i) :
      path (e::t) 0 * e.1 < path (e::t) i * e.1 + i*e.2 := by
    rw [path_zero g,height,path,ite_eq_right (by omega)]
    have q := below b a h (show 0 < i-e.1 by omega)
    have v : (i-e.1)*e.2 + e.1*e.2 = i*e.2 := by rw [← add_mul,Nat.sub_add_cancel hi.le]
    nlinarith
  refine ⟨a,by rw [path_zero g,z,height],?_,w⟩
  intro i
  obtain r|r|r := lt_trichotomy i e.1
  · rw [path_zero g,height,path,ite_eq_left r]
    nlinarith [(rise_bounds a r.le).1]
  · rw [r,path_zero g,height,z]
    nlinarith
  exact (w i r).le

theorem faithful (a : Good l) (b : Good t) (g : path l = path t) : l = t := by
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons f t =>
      have h := congrFun g 0
      rw [path_zero b,path,height] at h
      have := (good_cons.mp b).1.2
      omega
  | cons e l ih =>
    cases t with
    | nil =>
      have h := congrFun g 0
      rw [path_zero a,path,height] at h
      have := (good_cons.mp a).1.2
      omega
    | cons f t =>
      have r := corner_path a
      rw [g] at r
      have q := r.unique (corner_path b)
      subst f
      congr 1
      apply ih (good_cons.mp a).2.1 (good_cons.mp b).2.1
      funext i
      simpa only [path_shift] using congrFun g (e.1+i)

theorem segment_eq (u : Concave p) (a : Corner p e) (h : x < e.1) :
    p x = p e.1 + rise e x := by
  obtain ⟨v,j,g,_⟩ := a
  have w := u.1 h.le
  have c : p x*e.1 = (p x-p e.1)*e.1 + p e.1*e.1 := by
    rw [← add_mul,Nat.sub_add_cancel w]
  have f : rise e x = p x-p e.1 := by
    apply (rise_iff v h.le).mpr
    constructor
    · have t := g x
      rw [j] at t
      nlinarith
    by_cases b : x = 0
    · subst x
      rw [zero_mul,add_zero,j,Nat.add_sub_cancel]
      have := v.1
      omega
    have t := u.2 0 x e.1 (by omega) h
    rw [Nat.sub_zero,Nat.sub_zero,j] at t
    have e' : (e.2+p e.1)*(e.1-x)+(e.2+p e.1)*x=(e.2+p e.1)*e.1 := by
      rw [← mul_add,Nat.sub_add_cancel h.le]
    nlinarith
  rw [f,Nat.add_sub_of_le w]
end ConeCount
