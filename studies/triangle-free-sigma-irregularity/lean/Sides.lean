import Pairs

/-! A full edge supplies two independent classes. Missing cross-pairs are
counted as an actual finite set, with its two incidence functions. -/
namespace Irregularity
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]
variable {G : Graph V} {A B : Finset V} {x y : V}

structure Parts (A B : Finset V) : Prop where
  disj : Disjoint A B
  cover : A ∪ B = univ

structure Sides (G : Graph V) (A B : Finset V) : Prop extends Parts A B where
  left : ∀ {x y}, x ∈ A → y ∈ A → ¬ G.adj x y
  right : ∀ {x y}, x ∈ B → y ∈ B → ¬ G.adj x y

def holes (G : Graph V) (A B : Finset V) :=
  (A ×ˢ B).filter (fun e => ¬ G.adj e.1 e.2)

def CompleteBipartite (G : Graph V) : Prop :=
  ∃ A B, Sides G A B ∧ ∀ x ∈ A, ∀ y ∈ B, G.adj x y

theorem Parts.mem (p : Parts A B) (x : V) : x ∈ A ∨ x ∈ B := by
  rw [← mem_union,p.cover]; exact mem_univ x

theorem Parts.total (p : Parts A B) : count A + count B = n V := by
  have q := card_union_of_disjoint p.disj
  rw [p.cover,card_univ] at q
  unfold count n; omega

theorem Parts.split (p : Parts A B) (f : V → ℤ) :
    (∑ x, f x) = (∑ x ∈ A, f x)+(∑ x ∈ B, f x) := by
  rw [← sum_union p.disj, p.cover]

theorem Sides.flip (p : Sides G A B) : Sides G B A :=
  ⟨⟨p.disj.symm,by rw [union_comm,p.cover]⟩,p.right,p.left⟩

theorem Sides.free (p : Sides G A B) : Free G := by
  intro x y z xy xz
  rcases p.mem x with a|b
  · exact p.right ((p.mem y).resolve_left fun c => p.left a c xy)
      ((p.mem z).resolve_left fun c => p.left a c xz)
  · exact p.left ((p.mem y).resolve_right fun c => p.right b c xy)
      ((p.mem z).resolve_right fun c => p.right b c xz)

theorem Full.sides (t : Full G) (f : Free G) : ∃ A B, Sides G A B := by
  obtain ⟨a,b,e,h⟩ := t
  have eq : N G a ∪ N G b = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (f.disjoint e)]
    unfold d count n at h; omega
  exact ⟨_,_,⟨f.disjoint e,eq⟩,
    fun u v => f (mem_N.mp u) (mem_N.mp v),
    fun u v => f (mem_N.mp u) (mem_N.mp v)⟩

omit [Fintype V] in
theorem mem_hole {e : V × V} :
    e ∈ holes G A B ↔ (e.1 ∈ A ∧ e.2 ∈ B) ∧ ¬ G.adj e.1 e.2 := by
  simp [holes]

omit [Fintype V] in
theorem blank : count (holes G A B) = 0 ↔ ∀ x ∈ A, ∀ y ∈ B, G.adj x y := by
  simp only [count,Int.natCast_eq_zero,card_eq_zero]
  constructor
  · intro z a ha b hb
    by_contra t
    have m : (a,b) ∈ holes G A B := mem_hole.mpr ⟨⟨ha,hb⟩,t⟩
    rw [z] at m
    exact notMem_empty _ m
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro e m
    obtain ⟨⟨a,b⟩,na⟩ := mem_hole.mp m
    exact na (h _ a _ b)

theorem Sides.restrict (p : Sides G A B) (a : x ∈ A) :
    d G x = ∑ y ∈ B, if G.adj x y then 1 else 0 := by
  rw [sum_d,p.split]
  have z : (∑ y ∈ A, if G.adj x y then (1:ℤ) else 0) = 0 :=
    sum_eq_zero (fun y h => by simp [p.left a h])
  rw [z,zero_add]

theorem Sides.absent (p : Sides G A B) (a : x ∈ A) (v : ℤ) :
    (∑ y ∈ B, if ¬ G.adj x y then v else 0) = (count B - d G x)*v := by
  rw [p.restrict a]
  simp_rw [show ∀ y, (if ¬ G.adj x y then v else 0) =
      v - (if G.adj x y then (1:ℤ) else 0)*v by intro y; by_cases e : G.adj x y <;> simp [e]]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,sub_mul]; rfl

theorem Sides.weight (p : Sides G A B) (f g : V → ℤ) :
    (∑ e ∈ holes G A B, (f e.1+g e.2)) =
      (∑ x ∈ A, (count B - d G x)*f x) + (∑ y ∈ B, (count A - d G y)*g y) := by
  rw [holes,sum_add_distrib,sum_filter,sum_product,sum_filter,sum_product]
  congr 1
  · exact sum_congr rfl fun x hx => p.absent hx (f x)
  · rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    simp_rw [show ∀ x, G.adj x y ↔ G.adj y x from fun _ => ⟨G.symm,G.symm⟩]
    exact p.flip.absent hy (g y)

theorem Sides.masses (p : Sides G A B) :
    (∑ x ∈ A, d G x) = count A * count B - count (holes G A B) ∧
    (∑ y ∈ B, d G y) = count A * count B - count (holes G A B) := by
  have l := p.weight (fun _ => 1) (fun _ => 0)
  have r := p.weight (fun _ => 0) (fun _ => 1)
  unfold count at *
  simp only [zero_add,add_zero,mul_one,mul_zero,sum_const,sum_sub_distrib,
    nsmul_eq_mul,mul_zero] at l r
  constructor <;> linarith

theorem Sides.total_mass (p : Sides G A B) :
    S G = 2*(count A * count B - count (holes G A B)) := by
  rw [S,p.split,p.masses.1,p.masses.2]; ring

theorem Sides.payment (p : Sides G A B) :
    deficit G = 2*(∑ e ∈ holes G A B, (d G e.1+d G e.2)) := by
  rw [deficit,p.weight,Q,p.split]
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, ← sq]
  rw [p.total_mass,p.masses.1,p.masses.2,← p.total]
  ring

end
end Irregularity
