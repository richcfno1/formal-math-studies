import Gluing

/-!
# A local test for exact multiplicativity

Each interface is tested on its own two factors. Only the interior
factors have a rank condition. No compatibility choices between tests
are required.
-/
namespace Projective
open Finset Matrix
variable {H I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix H I ℝ} {B : Matrix I J ℝ} {C : Matrix J K ℝ} {a b c : ℝ}

omit [Fintype J] [Nonempty J] in
theorem factors_exact (ha : Interior a) (hb : Interior b)
    (hA : Cap A a) (hB : Cap B b) (he : Exact (A*B) (a*b)) :
    Exact A a ∧ Exact B b := by
  obtain ⟨i,j,k,l,_,_,_,_,_,h,g,⟨_,⟨s,hs⟩,⟨t,ht⟩⟩,_⟩ := (exact_product_iff ha hb hA hB).mp he
  exact ⟨⟨hA,i,j,s,t,corner_rows h hs ht⟩,⟨hB,s,t,k,l,corner_cols g hs ht⟩⟩

/-- Three factors align exactly iff the pairs do and the middle rank is at most two. -/
theorem local_triple (ha : Interior a) (hb : Interior b) (hc : Interior c)
    (hA : Cap A a) (hB : Cap B b) (hC : Cap C c) :
    Exact (A*(B*C)) (a*(b*c)) ↔
      Exact (A*B) (a*b) ∧ B.rank ≤ 2 ∧ Exact (B*C) (b*c) := by
  constructor
  · intro he
    have hR := (factors_exact ha (interior_mul hb hc) hA (product_cap hb hc hB hC) he).2
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ :=
      (exact_triple_iff ha hb hc hA hB hC).mp he
    rw [← Matrix.mul_assoc,← mul_assoc] at he
    exact ⟨(factors_exact (interior_mul ha hb) hc (product_cap ha hb hA hB) hC he).1,
      shape_rank eq,hR⟩
  · rintro ⟨hL,hr,hR⟩
    exact (exact_triple_iff ha hb hc hA hB hC).mpr (glue ha hb hc hA hB hC hL hr hR)

/-- Check just adjacent products and individual interior ranks. -/
def localTests : {H I : Type} → [Fintype I] → Layer H I → Cascade K I → Prop
  | _, _, _, A, .last B => Exact (A.data*B.data) (A.rate*B.rate)
  | _, _, _, A, @Cascade.next _ _ _ _ _ B C =>
    Exact (A.data*B.data) (A.rate*B.rate) ∧ B.data.rank ≤ 2 ∧ localTests B C

omit [Fintype I] [Nonempty I] in
theorem cascade_induction (C : Cascade K I) : ∀ {H : Type} [Fintype I] [Nonempty I] (A : Layer H I),
    Exact (A.data * composite C) (A.rate * budget C) ↔ localTests A C := by
  induction C with
  | last B => intros; rfl
  | next B C ih =>
    intro H fi ne A
    obtain ⟨hc,hC⟩ := cascade_cap C
    rw [composite,budget,localTests,
      local_triple A.inside B.inside hc A.bound B.bound hC,ih B]

theorem local_to_global (A : Layer H I) (C : Cascade K I) :
    Exact (A.data * composite C) (A.rate * budget C) ↔ localTests A C :=
  cascade_induction C A

theorem constructive_local (A : Layer H I) (C : Cascade K I) :
    localTests A C ↔ ∃ i j k l p u v x, Frame (A.data i) (A.data j) A.rate p u x ∧
        moment (link u v) x = 0 ∧ carries k l C v x := by
  rw [← local_to_global,cascade_equality]

variable [DecidableEq I] {D : Matrix I I ℝ}

theorem square_rank_test (ha : Interior a) (h : Cap D a) (n : ℕ) :
    tau (D^(n+3)) = a^(n+3) ↔ tau (D^2) = a^2 ∧ D.rank ≤ 2 := by
  rw [test_iff ha h n,← test_iff ha h 0]
  have h2 : Cap (D^2) (a^2) := power_cap ha h 1
  have h3 : Cap (D^3) (a^3) := power_cap ha h 2
  have aux {M : Matrix I I ℝ} {r : ℝ} (hc : Cap M r) :
      tau M = r ↔ Exact M r :=
    ⟨fun e => e ▸ tau_exact hc.1,fun e => exact_unique (tau_exact hc.1) e⟩
  change tau (D^3) = a^3 ↔ _
  rw [aux h3,aux h2,show D^3 = D*(D*D) by rw [pow_succ',sq],
    show a^3 = a*(a*a) by ring, sq D,sq a,local_triple ha ha ha h h h]
  exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,e.1⟩⟩

end Projective
