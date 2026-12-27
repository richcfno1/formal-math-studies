import Prefix
import RelayFlow
import Rigidity

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] (G : Fabric I V)

def Universal (Q : Quota I) := ∃ z, Safe G Q z ∧ ∀ d, Hose G d → Routes G Q d (twoHop G z d)

variable {G} (Q : Quota I) {d : Demand V}

theorem exact_cuts (hd : Admissible G d) :
    Routable G Q d ↔ Cuts (target G) (budget G Q) := by
  constructor
  · rintro ⟨f,h⟩
    exact (share_test (budget_nonneg G Q) (budget_sym G Q) _).mp ⟨_,charge_shares G hd h⟩
  · intro h
    obtain ⟨z,hz⟩ := plan_of_cuts h
    exact ⟨_,route G hz (fits G hd)⟩

theorem universality (hd : Admissible G d) : Routable G Q d ↔ Universal G Q := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := plan_of_cuts ((exact_cuts Q hd).mp h)
    exact ⟨z,hz, fun _ => route G hz⟩
  · rintro ⟨z,_,hz⟩
    exact ⟨_,hz d (fits G hd)⟩

theorem uniform_test (hd : Admissible G d) {h : ℝ} (hn : 0 ≤ h) :
    Routable G (uniform I h hn) d ↔
      ∀ k, need (target G) (initial G k) ≤ h*room G (initial G k) := by
  rw [exact_cuts _ hd,prefix_test]

variable (G) [Nontrivial I]

theorem room_pos {U : Finset I} (hU : U.Nonempty) : 0 < room G U := by
  have e := double G zero_le_one U
  rw [one_mul] at e
  rw [← e]
  let Q := uniform I 1 zero_le_one
  let v (a b : I) := if a ∈ U ∨ b ∈ U then budget G Q a b/2 else 0
  have hp (a b : I) : 0 ≤ v a b := by
    unfold v
    split
    · exact div_nonneg (budget_nonneg _ _ _ _) (by norm_num)
    · exact le_rfl
  obtain ⟨i,hi⟩ := hU
  obtain ⟨j,hj⟩ := exists_ne i
  have ha : 0 < v i j := by
    have h1 := mass_pos G i
    have h2 := mass_pos G j
    simp [v,hi,budget,Q,uniform,hj.symm]
    positivity
  exact sum_pos' (fun a _ => sum_nonneg fun b _ => hp a b)
    ⟨i,mem_univ _,sum_pos' (fun b _ => hp i b) ⟨j,mem_univ _,ha⟩⟩

def price (i : I) := need (target G) (initial G i) / room G (initial G i)

def optimum := (univ.image (price G)).max' (univ_nonempty.image _)

theorem initial_pos (i : I) : 0 < room G (initial G i) :=
  room_pos G ⟨i,(mem_initial _ _ _).mpr le_rfl⟩

theorem price_nonneg (i : I) : 0 ≤ price G i := by
  exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (mass_pos G j).le (G.rate_nonneg j))
    (initial_pos G i).le

theorem at_peak : ∃ k, price G k = optimum G := by
  have e : optimum G ∈ univ.image (price G) := max'_mem _ _
  obtain ⟨k,_,h⟩ := mem_image.mp e
  exact ⟨_,h⟩

theorem optimum_nonneg : 0 ≤ optimum G := by
  obtain ⟨k,h⟩ := at_peak G
  rw [← h]
  exact price_nonneg _ _

variable {G}

theorem optimum_iff (hd : Admissible G d) {h : ℝ} (hn : 0 ≤ h) :
    Routable G (uniform I h hn) d ↔ optimum G ≤ h := by
  rw [uniform_test hd hn]
  constructor
  · intro e
    apply max'_le
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact (div_le_iff₀ (initial_pos G k)).mpr (e k)
  · intro h k
    apply (div_le_iff₀ (initial_pos G k)).mp
    exact le_trans (show price G k ≤ optimum G from
      le_max' _ _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩)) h

def best (G : Fabric I V) := uniform I (optimum G) (optimum_nonneg G)

theorem peak_plan (hd : Admissible G d) : Universal G (best G) :=
  (universality _ hd).mp ((optimum_iff hd (optimum_nonneg G)).mpr le_rfl)

theorem mandatory (hd : Admissible G d) {f : Flow V} (hf : Routes G (best G) d f)
    {k : I} (hk : price G k = optimum G) {u v : V}
    (hu : G.rate k ≤ G.rate (G.group u)) (hne : G.group u ≠ G.group v) :
    load f u v = optimum G*G.weight u*G.weight v ∧
      (G.rate (G.group v) < G.rate k → spent G f (G.group v) (G.group u) = 0) := by
  have ht : need (target G) (initial G k) = Cut (budget G (best G)) (initial G k) := by
    rw [best,double]
    exact (div_eq_iff (initial_pos G k).ne').mp hk
  have h := tight_links hd hf ht ((mem_initial _ _ _).mpr hu) hne
  simpa [best,uniform,hne,mem_initial] using h

end Relay
