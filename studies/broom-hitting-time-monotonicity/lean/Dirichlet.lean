import RandomWalk

/-! Dirichlet uniqueness and conservation of current. -/
namespace Broom
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]
variable {G : Graph V} {y : V} {f g : V → ℝ}

def mass (G : Graph V) := ∑ x, deg G x

theorem mass_lower (h : Connected G) (size : 2 ≤ Fintype.card V) : 2 ≤ mass G := by
  have q : 1 < #(univ : Finset V) := by rw [card_univ]; omega
  have lo (x : V) (_ : x ∈ univ) : 1 ≤ deg G x := by
    obtain ⟨y,_,ne⟩ := exists_mem_ne q x
    have p := deg_pos h ne.symm
    have t : 0 < #(G.N x) := by unfold deg at p; exact_mod_cast p
    unfold deg
    exact_mod_cast t
  have u := sum_le_sum lo
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at u
  exact le_trans (by exact_mod_cast size) u

theorem flux (G : Graph V) (f : V → ℝ) : (∑ x, lap G f x) = 0 := by
  let w (x y : V) := if y ∈ G.N x then f x-f y else 0
  have row (x : V) : lap G f x = ∑ y, w x y := by
    unfold w
    rw [← sum_filter]
    have eq : univ.filter (fun y => y ∈ G.N x) = G.N x := by ext; simp
    rw [eq]; rfl
  have symm (x y : V) : w x y = -w y x := by
    have m : y ∈ G.N x ↔ x ∈ G.N y := ⟨G.symm,G.symm⟩
    unfold w
    simp only [m]; split <;> ring
  simp_rw [row]
  have e : (∑ x, ∑ y, w x y) = - ∑ x, ∑ y, w x y := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun y _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => symm x y
  linarith

theorem at_root (h : ∀ x, x ≠ y → lap G f x = deg G x) :
    lap G f y = deg G y - mass G := by
  have t : (∑ x ∈ univ.erase y, lap G f x) = (∑ x ∈ univ.erase y, deg G x) :=
    sum_congr rfl fun x hx => h x (mem_erase.mp hx).1
  have u := add_sum_erase univ (lap G f) (mem_univ y)
  have v := add_sum_erase univ (deg G) (mem_univ y)
  unfold mass
  linarith [flux G f]

theorem maximum (c : Connected G) (h : ∀ x, x ≠ y → lap G f x = 0) (u : V) :
    f u ≤ f y := by
  obtain ⟨r,_,step⟩ := c y
  obtain ⟨v,_,hv⟩ := exists_max_image univ f ⟨y,mem_univ y⟩
  let T := univ.filter (fun z => f z=f v)
  have ne : T.Nonempty := ⟨v,by simp [T]⟩
  obtain ⟨x,hx,min⟩ := exists_min_image _ r ne
  have t := (mem_filter.mp hx).2
  by_cases eq : x=y
  · rw [eq] at t; rw [t]; exact hv _ (mem_univ _)
  obtain ⟨z,m,a⟩ := step x eq
  have l : ∀ i ∈ G.N x, 0 ≤ f x - f i := fun i _ => sub_nonneg.mpr (t.symm ▸ hv i (mem_univ i))
  have q := single_le_sum l m
  change f x-f z ≤ lap G f x at q
  rw [h x eq] at q
  have b : z ∈ T := mem_filter.mpr ⟨mem_univ z,by linarith [l z m]⟩
  exact False.elim (not_lt_of_ge (min z b) a)

theorem shift (c : Connected G) (h : ∀ x, x ≠ y → lap G f x = lap G g x) (x : V) :
    f x = g x + (f y - g y) := by
  have t (v : V) (ne : v ≠ y) : lap G (fun a => f a-g a) v = 0 := by
    rw [lap]
    simp_rw [show ∀ z, f v-g v-(f z-g z) = (f v-f z)-(g v-g z) by intro;ring]
    rw [sum_sub_distrib,← lap,← lap,h v ne,sub_self]
  linarith [maximum c t x, maximum c t y,maximum c (f:=fun a => g a-f a) (y:=y)
    (by intro v ne;rw [lap];simp_rw [show ∀ z, g v-f v-(g z-f z) = (g v-g z)-(f v-f z) by intro;ring]
        rw [sum_sub_distrib,← lap,← lap,h v ne,sub_self]) x]

end
end Broom
