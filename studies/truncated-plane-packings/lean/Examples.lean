import Patterns
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite

/-! Finite-field models and simultaneous sharpness of both profiles. -/

namespace PlanePack
open Finset
noncomputable section

variable {K : Type} [Field K]

def row (a b : K) : Option K → K
  | none => a
  | some s => b-s*a

theorem row_inj {a b c d : K} (h : row a b = row c d) : a=c ∧ b=d := by
  refine ⟨congrFun h none,?_⟩
  simpa [row] using congrFun h (some 0)

theorem same (a b c d s : K) :
    row a b (some s) = row c d (some s) ↔ s*(a-c)=b-d := by
  rw [row,row,sub_eq_sub_iff_sub_eq_sub,mul_sub,eq_comm]

theorem one_equal (a b c d : K) (hne : row a b ≠ row c d) :
    ∃! i, row a b i = row c d i := by
  by_cases he : a=c
  · refine ⟨none,he,fun i hi => ?_⟩
    cases i with
    | none => rfl
    | some s =>
      have h := (same a b c d s).mp hi
      rw [he,sub_self,mul_zero] at h
      exact (hne (by rw [he,sub_eq_zero.mp h.symm])).elim
  · have hn := sub_ne_zero.mpr he
    refine ⟨some ((b-d)/(a-c)),(same ..).mpr (div_mul_cancel₀ _ hn),fun i hi => ?_⟩
    cases i with
    | none => exact (he hi).elim
    | some s => exact congrArg some ((eq_div_iff hn).mpr ((same ..).mp hi))

variable [DecidableEq K] [Fintype K]

def net (K : Type) [Field K] [DecidableEq K] [Fintype K] : Finset (Option K → K) :=
  (univ : Finset (K × K)).image fun ab => row ab.1 ab.2

theorem row_mem (a b : K) : row a b ∈ net K :=
  mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩

theorem net_plane (K : Type) [Field K] [DecidableEq K] [Fintype K] :
    Plane (Fintype.card K) (net K) := by
  have hd : Fintype.card (Option K)=Fintype.card K+1 := Fintype.card_option
  have hl : Linear (net K) := by
    intro x hx y hy
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c,d⟩,_,rfl⟩ := mem_image.mp hy
    exact one_equal a b c d
  have ho : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hs : ¬Star (net K) := by
    rintro ⟨i,v,h⟩
    cases i with
    | none =>
      have ha : (0:K)=v := h _ (row_mem 0 0)
      have hb : (1:K)=v := h _ (row_mem 1 0)
      exact zero_ne_one (ha.trans hb.symm)
    | some s =>
      have ha := h _ (row_mem 0 0)
      have hb := h _ (row_mem 0 1)
      simp only [row,mul_zero,sub_zero] at ha hb
      exact zero_ne_one (ha.trans hb.symm)
  refine ⟨⟨ho,hd,hl,degree_bound hd hl hs⟩,?_⟩
  unfold net
  rw [card_image_of_injOn,card_univ,Fintype.card_prod,sq]
  intro x _ y _ he
  exact Prod.ext (row_inj he).1 (row_inj he).2

def arc (S : Finset K) : Finset (Option K → K) :=
  S.image fun a => row a (a^2)

theorem arc_card (S : Finset K) : (arc S).card=S.card := by
  exact card_image_of_injOn fun _ _ _ _ he => (row_inj he).1

theorem arc_sub (S : Finset K) : arc S ⊆ net K := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact row_mem _ _

omit [DecidableEq K] [Fintype K] in
theorem chord {x y s : K} (hn : x ≠ y)
    (h : row x (x^2) (some s) = row y (y^2) (some s)) : s = x+y := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [(same ..).mp h]
  ring

theorem sparse_arc {S : Finset K} (h : Sidon S) : Sparse (arc S) := by
  apply pairs_sparse
  intro i x hx y hy hxy hi a ha b hb hab hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  have hn : u ≠ v := by rintro rfl; exact hxy rfl
  have hn' : r ≠ t := by rintro rfl; exact hab rfl
  cases i with
  | none => exact (hn hi).elim
  | some s =>
    rcases h u hu v hv hn r hr t ht hn' ((chord hn hi).symm.trans (chord hn' hj))
      with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem sparse_exists {t : ℕ} (h : t^3 < Fintype.card K) :
    ∃ H ⊆ net K, H.card=t ∧ Sparse H := by
  obtain ⟨S,hs,hk⟩ := sidon_exists h
  exact ⟨arc S,arc_sub _,(arc_card S).trans hs,sparse_arc hk⟩

theorem prime_plane {q : ℕ} [Fact q.Prime] : Plane q (net (ZMod q)) := by
  simpa only [ZMod.card] using net_plane (ZMod q)

end
end PlanePack
