import Instability
import Routes
import Tariffs
import Policy

/-! Fixed-level reconfiguration and the exact cost of forbidding relocation. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

theorem optimal_routes (hw : Windows W) {Z : Finset ℕ} (h : Opt W b H) (z : Opt W b Z) :
    Route W b H Z (H \ Z).card ∧ ∀ n, Route W b H Z n → (H \ Z).card ≤ n := by
  have eq := le_antisymm (h.2 _ z.1) (z.2 _ h.1)
  exact ⟨shortest hw h.1 z.1 eq,fun _ e => route_lower e⟩

theorem immutable_lower {k : ℕ} (pos : 0 < k) {Z : Finset ℕ}
    (h : Opt (chain k) 7 H) (sub : H ⊆ Z) (z : Robust (chain k) Z 8) : k+2 ≤ Z.card := by
  by_contra! small
  have e := cover_unique ((eight k).mp z) (by omega) (by omega : Z.card ≤ k+1)
  rw [(seven_opt k).mp h,e] at sub
  have a : 13 ∈ pins 1 k := pin_mem.mpr ⟨0,pos,rfl⟩
  obtain ⟨r,_,eq⟩ := pin_mem.mp (sub a)
  omega

theorem immutable {k : ℕ} (pos : 0 < k) (h : Opt (chain k) 7 H) :
    ∃ Z, H ⊆ Z ∧ Robust (chain k) Z 8 ∧ Z.card = k+2 := by
  let Z := insert 0 (insert (6*(2*k+1)+8) H)
  have sub : H ⊆ Z := (subset_insert ..).trans (subset_insert ..)
  have hz : Robust (chain k) Z 8 := by
    rw [eight]
    intro i lo hi
    by_cases l : i = 0
    · exact ⟨0,mem_insert_self ..,by simp [l,segment]⟩
    by_cases r : i = 2*k+1
    · exact ⟨_, mem_insert_of_mem (mem_insert_self (6*(2*k+1)+8) H),
        by simp only [segment,mem_Icc]; split_ifs; omega⟩
    obtain ⟨t,a,c⟩ := (seven k).mp h.1 i (by omega) (by omega)
    exact ⟨t,sub a,c⟩
  refine ⟨Z,sub,hz,le_antisymm ?_ (immutable_lower pos h sub hz)⟩
  have eq := ((seven_opt k).mp h)
  have size : H.card = k := by rw [eq,pin_size]
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans_eq
    (congrArg (fun x => x+1) size)) 1)

theorem optimal_policy (hw : Windows W) {D : Finset ℕ} (h : Robust W D b) {n : ℕ}
    (bound : ∀ k ∈ D, k < n) :
    ∃ P act, Priority W P ∧ Policy W (prune W D b n) b P act ∧
      ∀ Z ⊆ D, Robust W Z b → ∀ c : ℕ → ℕ, Antitone c →
        ∑ k ∈ prune W D b n, c k ≤ ∑ k ∈ Z, c k := by
  obtain ⟨P,hp⟩ := priority_exists W
  obtain ⟨act,ha⟩ := (online hw hp).mp (prune_spec h n).1
  exact ⟨P,act,hp,ha,fun _ sub z _ mono => cheapest hw h mono bound sub z⟩

end Outage
