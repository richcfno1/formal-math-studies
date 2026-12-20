import Score
import Mathlib.Data.List.Permutation

namespace Quadrant
noncomputable section
open Finset
variable {u v w : Word} {n i j : ℕ}

open scoped Classical

def family (n : ℕ) : Finset Word :=
  (List.range n).permutations.toFinset.filter Avoid

theorem belongs : w ∈ family n ↔ Valid n w := by
  simp [family,Valid,List.mem_permutations]

theorem empty : family 0 = {[]} := by
  ext w
  rw [belongs,Valid]
  simp only [List.range_zero,List.perm_nil,mem_singleton]
  constructor
  · exact And.left
  rintro rfl
  exact ⟨rfl,fun a x b e => by simp at e⟩

theorem join_unique {a b : Word} {k : ℕ} (hi : i ≤ n) (hk : k ≤ n)
    (hu : Valid i u) (ha : Valid k a)
    (e : join n (n-i) u v = join n (n-k) a b) :
    i=k ∧ u=a ∧ v=b := by
  have neq {i : ℕ} {w : Word} (h : i ≤ n) (q : Valid i w) : n ∉ lift (n-i) w := by
    intro g
    obtain ⟨y,hy,e⟩ := List.mem_map.mp g
    have := (info.mp q).2.2.1 _ hy
    omega
  rcases cut e with ⟨t,h,_⟩|⟨h,_,g⟩|⟨t,h,_⟩
  · exact (neq hi hu (by rw [h]; simp)).elim
  · have d := congrArg List.length h
    simp only [lift,List.length_map,(info.mp ha).1,(info.mp hu).1] at d
    subst k
    exact ⟨rfl,lift_inj _ h.symm,g.symm⟩
  exact (neq hk ha (by rw [h]; simp)).elim

abbrev Block := Σ _ : ℕ, Word × Word

def pairs (n : ℕ) : Finset Block :=
  (range (n+1)).sigma (fun i => family i ×ˢ family (n-i))

theorem pair_mem {z : Block} : z ∈ pairs n ↔
    z.1 ≤ n ∧ Valid z.1 z.2.1 ∧ Valid (n-z.1) z.2.2 := by
  simp [pairs,belongs]

theorem convolution {M : Type*} [AddCommMonoid M] (f : Word → M) (n : ℕ) :
    ∑ w ∈ family (n+1), f w =
    ∑ i ∈ range (n+1), ∑ u ∈ family i, ∑ v ∈ family (n-i), f (join n (n-i) u v) := by
  let F (z : Block) := join n (n-z.1) z.2.1 z.2.2
  have t : ∑ z ∈ pairs n, f (F z) = ∑ w ∈ family (n+1), f w := by
    apply sum_bij (fun z _ => F z)
    · intro z h
      obtain ⟨a,b,c⟩ := pair_mem.mp h
      exact belongs.mpr (joined (Nat.add_sub_of_le a) b c)
    · rintro ⟨i,u,v⟩ p ⟨k,a,b⟩ q e
      simp only [pair_mem] at p q
      obtain ⟨rfl,rfl,rfl⟩ := join_unique p.1 q.1 p.2.1 q.2.1 e
      rfl
    · intro w h
      obtain ⟨i,j,u,v,rfl,a,b,rfl⟩ := decompose (belongs.mp h)
      refine ⟨⟨i,u,v⟩,pair_mem.mpr ?_,?_⟩
      · simp [a,b]
      simp [F]
    exact fun _ _ => rfl
  rw [← t,pairs,sum_sigma]
  simp only [sum_product,F]

end
end Quadrant
