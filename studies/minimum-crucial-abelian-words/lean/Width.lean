import Projection
namespace Minimum.Profile
open Finset
variable {n k : ℕ} (P : Profile n k)

theorem bound (hn : 100*k*k≤n) : k*n≤P.p P.N+k+1 := by
  by_cases h : P.p P.N < k*n
  · obtain ⟨i,r,ir,ig,rg,own⟩ := P.clustered h hn
    let A : Anchor P := ⟨i,r,ir,ig,rg,own⟩
    have d := A.projection.deficit
    change k*Fintype.card P.rare ≤ (∑ i : P.rare, P.y i.val)+P.y P.N+1 at d
    rw [Fintype.card_coe,← sum_subtype P.rare (fun _ => Iff.rfl)] at d
    have w (u : Fin n) (_ : u ∈ univ) :
        k+(if u ∈ P.rare then P.y u else 0)
          + (if u ∈ ({P.N} : Finset (Fin n)) then P.y P.N else 0) ≤
        P.y u + (if u ∈ P.rare then k else 0)
          + (if u ∈ ({P.N} : Finset (Fin n)) then k else 0) := by
      by_cases ne : u=P.N
      · simp [ne,P.mem,Nat.add_comm]
      · simp only [mem_singleton,ne,ite_false,P.mem,ne_eq,not_false_eq_true,true_and]
        split <;> omega
    have x := sum_le w
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,full,pay,pay,pay,
      card_singleton,←sum_filter,filter_mem_eq_inter,univ_inter] at x
    have t : (∑ i, P.y i) ≤ P.p P.N := P.total
    linarith only [t,x,d]
  · omega
end Minimum.Profile
