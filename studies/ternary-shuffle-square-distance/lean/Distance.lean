import Bridge
namespace Twins
open Finset
open scoped Classical
variable {n m : ℕ}

/-- Candidate lengths of either one of two equal scattered copies. -/
noncomputable def lengths (w : Word n) := (range (n+1)).filter (Copies w)

noncomputable def best (w : Word n) := (lengths w).sup id

noncomputable def distance (w : Word n) := n-2*best w

/-- g(n,3) of Basu and Ruciński. -/
noncomputable def worst (n : ℕ) := univ.sup (fun w : Word n => distance w)

theorem copies_zero (w : Word n) : Copies w 0 := by
  exact ⟨Fin.elim0,Fin.elim0,fun {i} => Fin.elim0 i,fun {i} => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem copies_bound {w : Word n} (c : Copies w m) : 2*m ≤ n := by
  obtain ⟨f,g,a,b,d,_⟩ := c
  have D : Disjoint (univ.image f) (univ.image g) := by
    rw [disjoint_left]
    intro x A B
    obtain ⟨i,_,rfl⟩ := mem_image.mp A
    obtain ⟨j,_,e⟩ := mem_image.mp B
    exact d i j e.symm
  have h := card_le_univ (univ.image f ∪ univ.image g)
  rw [card_union_of_disjoint D,card_image_of_injective _ a.injective,
    card_image_of_injective _ b.injective,card_univ,Fintype.card_fin,Fintype.card_fin] at h
  omega

theorem best_attained (w : Word n) : Copies w (best w) := by
  have ne : (lengths w).Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),copies_zero w⟩⟩
  obtain ⟨i,g,e⟩ := exists_mem_eq_sup _ ne id
  rw [best,e]
  exact (mem_filter.mp g).2

theorem shortest {w : Word n} (h : Copies w m) : distance w ≤ n-2*m := by
  have b := copies_bound h
  have s : m≤best w := le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  rw [distance]
  omega

theorem worst_upper (n : ℕ) : worst n ≤ n :=
  Finset.sup_le fun _ _ => Nat.sub_le _ _

theorem worst_bound {t M E : ℕ} (ht : 0<t) (hM : M=2^E) (hE : 700000≤E)
    (h : 86016*t*(2*M) ≤ n) : t ≤ worst n := by
  obtain ⟨w,g⟩ := word_lower t ht hM hE h
  exact (g _ (best_attained w)).trans (le_sup (f:=fun z : Word n => distance z) (mem_univ w))

theorem linear_from {M E : ℕ} (hM : M=2^E) (hE : 700000≤E)
    (h : 86016*(2*M) ≤ n) : n ≤ (2*(86016*(2*M)))*worst n := by
  let C := 86016*(2*M)
  have p : 0<C := by
    have t : 0<M := by rw [hM]; exact Nat.two_pow_pos _
    dsimp only [C]
    omega
  have g : 0<n/C := Nat.div_pos h p
  have d : n/C ≤ worst n := by
    apply worst_bound g hM hE
    rw [mul_assoc,mul_comm (n/C),←mul_assoc]
    exact Nat.mul_div_le n C
  have e := Nat.div_add_mod n C
  have f := Nat.mod_lt n p
  have z := Nat.mul_le_mul_left C d
  have w := Nat.mul_le_mul_left C (show 1≤worst n by omega)
  change n ≤ (2*C)*worst n
  rw [mul_assoc]
  omega

theorem linear : ∃ C : ℕ, 0<C ∧ ∀ n : ℕ, C≤n → n≤(2*C)*worst n := by
  have a : ∃ E : ℕ, 700000≤E := ⟨700000,le_rfl⟩
  obtain ⟨E,e⟩ := a
  refine ⟨86016*(2*2^E),by positivity,?_⟩
  exact fun n => linear_from rfl e

end Twins
