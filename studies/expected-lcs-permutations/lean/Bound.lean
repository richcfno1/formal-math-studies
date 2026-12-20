import SiteCodes

namespace Permutations
namespace Prime

variable {p : ℕ} [Fact (Nat.Prime p)] {B : Type} [Fintype B]
variable {c : B → B → ℕ}

theorem total (z : Input p B) :
    ∑ w : Input p B, surcharge c z w =
      (∑ b, c z.2.1 b) * (p * ∑ b, c z.2.2 b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z.1]
  · rw [Fintype.sum_prod_type]
    simp only [surcharge, ite_true, ← Finset.mul_sum, ← Finset.sum_mul]
  · intro s _ d
    simp [surcharge, Ne.symm d]
  · simp

theorem cost {m : ℕ} (rw : ∀ b, ∑ d, c b d ≤ m * Fintype.card B) (z : Input p B) :
    ∑ w : Input p B, (4*p + surcharge c z w) ≤ (4*p + m^2) * Fintype.card (Input p B) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,smul_eq_mul,total]
  refine (Nat.add_le_add_left (Nat.mul_le_mul (rw z.2.1) (Nat.mul_le_mul_left p (rw z.2.2))) _).trans_eq ?_
  simp only [Input,Fintype.card_prod,ZMod.card]
  ring

theorem lift_rated (hp : 2 < p) {n m : ℕ} (h : Rated n m) (le : p ≤ n) :
    Rated (p^3) (4*p + m^2) := by
  obtain ⟨V,iv,hv,r,c,ri,bd,rc,rw⟩ := rated_restrict h (ZMod.card p) le
  have card : Fintype.card (Poly p) = p^3 := by
    simp only [Poly,Fintype.card_prod,ZMod.card]
    ring
  exact make_rated card (score r) (fun z w => 4*p + surcharge c z w)
    (score_inj ri bd) (uniform_code hp ri bd rc) (cost rw)

end Prime

theorem cube_rated {p : ℕ} (prime : Nat.Prime p) (hp : 2 < p) {k : ℕ} (le : p ≤ N^k) :
    Rated (p^3) (4*p + (804^k)^2) := by
  let : Fact (Nat.Prime p) := ⟨prime⟩
  exact Prime.lift_rated hp (rated_power rated_127 k) le

theorem finite_bound {p : ℕ} (prime : Nat.Prime p) (hp : 2 < p) {k : ℕ} (le : p ≤ N^k)
    {n : ℕ} (hn : n ≤ p^3) :
    ∃ q : Perm n → ℝ, Probability q ∧ expected q ≤ ((4*p + (804^k)^2 : ℕ) : ℝ) :=
  realize (cube_rated prime hp le) hn

end Permutations
