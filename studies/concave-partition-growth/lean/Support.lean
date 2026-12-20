import Diagram

noncomputable section
namespace ConeCount
open Finset

variable {e f : Edge} {l t : Chain} {x y u v : ℕ}

def cost (u v : ℕ) : Chain → ℕ
  | [] => 0
  | e::t => min (u*e.2) (v*e.1) + cost u v t

theorem cost_le (u v : ℕ) (l : Chain) : cost u v l ≤ u * height l := by
  induction l with
  | nil => simp [cost,height]
  | cons e t ih =>
    rw [cost,height,mul_add]
    exact add_le_add (min_le_left _ _) ih

theorem cost_at (l : Chain) (h : ∀ e ∈ l, u*e.2 ≤ v*e.1) :
    cost u v l = u * height l := by
  induction l with
  | nil => simp [cost,height]
  | cons e t ih =>
    rw [List.forall_mem_cons] at h
    rw [cost,height,mul_add,min_eq_left h.1,ih h.2]

theorem segment (u v : ℕ) (a : Valid e) (h : x < e.1) :
    min (u*e.2) (v*e.1) ≤ u*rise e x + v*x := by
  have g := (rise_bounds a h.le).1
  apply le_of_mul_le_mul_right _ a.1
  rcases le_total (u*e.2) (v*e.1) with r|r
  · rw [min_eq_left r]
    nlinarith [Nat.mul_le_mul_left u g,Nat.mul_le_mul_left x r]
  rw [min_eq_right r]
  have w := Nat.mul_le_mul_left (e.1-x) r
  have q : e.1=x+(e.1-x) := by omega
  nlinarith [Nat.mul_le_mul_left u g,congrArg (fun i => i*(v*e.1)) q,
    congrArg (fun i => i*(u*e.2)) q]

theorem support (u v : ℕ) (g : Good l) (x : ℕ) :
    cost u v l ≤ u * path l x + v*x := by
  induction l generalizing x with
  | nil => exact Nat.zero_le _
  | cons e t ih =>
    obtain ⟨a,b,_⟩ := good_cons.mp g
    rw [cost,path]
    split
    · rename_i h
      nlinarith [segment u v a h,cost_le u v t]
    rename_i h
    have t := ih b (x-e.1)
    have q : v*(x-e.1) + v*e.1 = v*x := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
    omega

theorem touches (g : Good l) (x : ℕ) :
    ∃ u v : ℕ, 0 < u ∧ u*path l x + v*x < cost u v l + u ∧
      ∀ f : Edge, Valid f → (∀ a ∈ l, slope a < slope f) → v*f.1 ≤ u*f.2 := by
  induction l generalizing x with
  | nil =>
    refine ⟨1,0,by decide,by simp [path,cost],?_⟩
    intros
    simp
  | cons e t ih =>
    obtain ⟨a,b,r⟩ := good_cons.mp g
    by_cases h : x < e.1
    · refine ⟨e.1,e.2,a.1,?_,?_⟩
      · have h' : ∀ j ∈ t, e.1 * j.2 ≤ e.2 * j.1 := by
          intro j hj
          rw [mul_comm e.1]
          exact ((slope_lt a (b.1 _ hj)).mp (r j hj)).le
        rw [path,ite_eq_left h,cost,cost_at _ h',mul_comm e.2 e.1,min_self]
        nlinarith [(rise_bounds a h.le).2]
      intro f hf h'
      rw [mul_comm e.1]
      exact ((slope_lt hf a).mp (h' _ List.mem_cons_self)).le
    obtain ⟨u,v,k,q,w⟩ := ih b (x-e.1)
    refine ⟨u,v,k,?_,fun f hf t' => w f hf (fun y hy => t' y (List.mem_cons_of_mem _ hy))⟩
    rw [cost,min_eq_right (w e a r),path,ite_eq_right h]
    have l : v*(x-e.1) + v*e.1 = v*x := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
    omega

theorem path_concave (g : Good l) : Concave (path l) := by
  constructor
  · intro i j h
    obtain ⟨u,v,p,e,_⟩ := touches g j
    have a := support u v g i
    by_contra! t
    have b := Nat.mul_le_mul_left u (show path l i+1 ≤ path l j by omega)
    rw [mul_add,mul_one] at b
    have := Nat.mul_le_mul_left v h
    omega
  intro i j k hi hk
  obtain ⟨u,v,p,e,_⟩ := touches g j
  have a := support u v g i
  have b := support u v g k
  have h := Nat.mul_lt_mul_of_pos_right e (show 0 < k-i by omega)
  have w := Nat.mul_le_mul_right (k-j) a
  have z := Nat.mul_le_mul_right (j-i) b
  have r : k-i=(k-j)+(j-i) := by omega
  have q : v*j*(k-i)=v*i*(k-j)+v*k*(j-i) := by
    zify [hi.le,hk.le,hi.le.trans hk.le]
    ring
  apply lt_of_mul_lt_mul_left' (a := u)
  rw [r] at h q ⊢
  nlinarith
end ConeCount
