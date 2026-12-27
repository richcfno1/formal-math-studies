import Moves

/-! The largest gap, measured between consecutive attainable totals, is exactly
the largest block. This remains sharp even with nonnegative prices. -/
namespace Rent
open Finset

variable {V : Type} [Fintype V] {C : V → V → ℤ} {x y : V → ℤ} {K : ℕ}

/-- The bracket covers every integer target in every nonnegative capped box. -/
def GapsAtMost (W : V → V → ℤ) (K : ℕ) : Prop :=
  ∀ l u : V → ℤ, 0 ≤ l → ∀ x y, Inside l u x → Inside l u y →
    Supports W x → Supports W y → ∀ T, total x < T → T ≤ total y →
    ∃ a b, Inside l u a ∧ Inside l u b ∧ Supports W a ∧ Supports W b ∧
      total a < T ∧ T ≤ total b ∧ total b - total a ≤ K

def Bounded (C : V → V → ℤ) (K : ℕ) := ∀ i, (block C i).card ≤ K

theorem block_pos (hc : Closed C) (i : V) : 0 < (block C i).card :=
  card_pos.mpr ⟨i, mem_self hc i⟩

/-- A bracket can be chosen on a chain of single-block moves. -/
theorem bracket (hc : Closed C) (hy : Supports C y) (T : ℤ) (ht : T ≤ total y)
    {x : V → ℤ} (hx : Supports C x) (hle : x ≤ y) (hs : total x < T) :
    ∃ a b i, x ≤ a ∧ a ≤ b ∧ b ≤ y ∧ Supports C a ∧ Supports C b ∧
      total a < T ∧ T ≤ total b ∧ total b - total a = (block C i).card := by
  classical
  have hne : x ≠ y := fun h => hs.not_ge (h.symm ▸ ht)
  obtain ⟨i,hz,hzy⟩ := step hc hx hy hle hne
  let z := raiseByOne x (block C i)
  have hxz : x ≤ z := raise_ge _ _
  have hd : total z = total x + (block C i).card := raise_total ..
  by_cases h : T ≤ total z
  · exact ⟨x,z,i,le_rfl,hxz,hzy,hx,hz,hs,h,by omega⟩
  · obtain ⟨a,b,j,hza,hab,hby,ha,hb,hl,hu,he⟩ :=
      bracket hc hy T ht hz hzy (lt_of_not_ge h)
    exact ⟨a,b,j,hxz.trans hza,hab,hby,ha,hb,hl,hu,he⟩
termination_by (T - total x).toNat
decreasing_by
  have := block_pos hc i
  change (T - total z).toNat < _
  omega

variable [Nonempty V]

theorem bounded_gaps (hc : Closed C) (hk : Bounded C K) : GapsAtMost C K := by
  intro l u _ x y hxi hyi hx hy T hl hu
  have hf := least_above hx hxi.1
  have hfy := least_above hy hyi.1
  obtain ⟨a,b,i,hfa,hab,hby,ha,hb,ha',hb',he⟩ :=
    bracket hc hy T hu (floor_support hc l) hfy (lt_of_le_of_lt (total_mono hf) hl)
  have hla := (floor_above hc l).trans hfa
  have hbu := hby.trans hyi.2
  have := hk i
  exact ⟨a,b,⟨hla,hab.trans hbu⟩,⟨hla.trans hab,hbu⟩,ha,hb,ha',hb',by omega⟩

/-- Isolate a chosen block by taking the column potential and allowing only
its block coordinates to rise. Every admissible price vector is an endpoint. -/
theorem isolate (hc : Closed C) (i : V) :
    ∃ x y, 0 ≤ x ∧ x ≤ y ∧ Supports C x ∧ Supports C y ∧
      total y - total x = (block C i).card ∧
      ∀ z, Inside x y z → Supports C z → z = x ∨ z = y := by
  classical
  let x := fun j => C j i + liftFloor C 0 i
  have hn : 0 ≤ x := by
    intro j
    have h : 0 - C j i ≤ liftFloor C 0 i := floor_ge C 0 j i
    change 0 ≤ C j i + _
    omega
  have hx : Supports C x := by
    intro j k
    have := hc.2 j k i
    unfold x
    omega
  have hf : follows C x i = block C i := by
    ext j
    rw [mem_follows, mem_block]
    unfold x Tied
    rw [hc.1]
    omega
  let y := raiseByOne x (block C i)
  have hy : Supports C y := by unfold y; rw [← hf]; exact raise_support hc hx i
  refine ⟨x,y,hn,raise_ge _ _,hx,hy,?_,?_⟩
  · rw [show total y = _ from raise_total x (block C i)]
    omega
  · intro z hz hs
    have out (j : V) (hj : j ∉ block C i) : z j = x j := by
      have hlo : x j ≤ z j := hz.1 j
      have hhi : z j ≤ x j + 0 := by simpa [y,raiseByOne,hj] using hz.2 j
      omega
    have eq (j : V) (hj : j ∈ block C i) : z i - z j = x i - x j :=
      (tied_iff hc i j).mp (mem_block.mp hj) z x hs hx
    by_cases h : z i = x i
    · left
      funext j
      by_cases hj : j ∈ block C i
      · have := eq j hj
        omega
      · exact out j hj
    · have hi : x i ≤ z i := hz.1 i
      have hi' : z i ≤ x i + 1 := by simpa [y,raiseByOne,mem_self hc] using hz.2 i
      right
      funext j
      by_cases hj : j ∈ block C i
      · have := eq j hj
        change z j = x j + _
        rw [ite_eq_left hj]
        omega
      · simp [y,raiseByOne,hj,out j hj]

theorem gaps_iff (hc : Closed C) : GapsAtMost C K ↔ Bounded C K := by
  refine ⟨fun h i => ?_, bounded_gaps hc⟩
  obtain ⟨x,y,hn,hxy,hx,hy,hd,honly⟩ := isolate hc i
  have := block_pos hc i
  obtain ⟨a,b,hax,hbx,ha,hb,hl,hu,he⟩ :=
    h x y hn x y ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hx hy (total y) (by omega) le_rfl
  rcases honly a hax ha with rfl|rfl <;> rcases honly b hbx hb with rfl|rfl <;> omega

end Rent
