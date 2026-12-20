import Termination

open Finset
namespace Clusteron
noncomputable section

def cut (n : ℕ) (h : State) := ((range n).filter fun i => h i = h 0).card
def depth (h : State) := (h 0).toNat

/-- The translation class with one two-room gap after r occupants. -/
def Shadow (n : ℕ) (h : State) (r : ℕ) : Prop :=
  ∃ x : ℤ, ∀ i, i < n → room h i = x + 2*i + (if i < r then 0 else 1)

theorem no_moves {n : ℕ} {h : State} (v : Valid n h) (e : choices n h = ∅)
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) : h j ≤ h i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    have hk := v.ordered j (j+1) (by omega) hj
    have he' : key h (j+1) ≠ key h j := fun he' =>
      notMem_empty _ (e ▸ (choice_iff.mpr ⟨hj,he'⟩ : j ∈ choices n h))
    have H := ih (by omega) (by omega)
    unfold key at hk he'
    omega

theorem terminal_shape {n : ℕ} {h : State} (v : Valid n h) (e : choices n h = ∅) :
    depth h ∈ Ico 1 n ∧ cut n h ∈ Ico 1 n ∧
    ∀ i, i < n → h i = if i < cut n h then (depth h : ℤ) else (depth h : ℤ)-1 := by
  let s := (range n).filter fun i => h i ≠ h 0
  obtain ⟨j,hj,hj0⟩ := v.varies
  have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hj0⟩⟩
  let r := s.min' hs
  have hr : r ∈ s := s.min'_mem hs
  obtain ⟨hrn,hr0⟩ := mem_filter.mp hr
  rw [mem_range] at hrn
  have hrp : 1 ≤ r := by
    by_contra hc
    rw [show r = 0 by omega] at hr0
    exact hr0 rfl
  have hb := v.bounds 0 (by omega)
  have hb' := v.bounds r hrn
  have hr' := no_moves v e 0 r (by omega) hrn
  have hd : (depth h:ℤ) = h 0 := by unfold depth;omega
  have A (i : ℕ) (hi : i < n) : h i = h 0 ↔ i < r := by
    constructor
    · intro he
      by_contra hc
      have := no_moves v e r i (by omega) hi
      omega
    · intro hir
      by_contra hne
      have hm : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi,hne⟩
      have hri : r ≤ i := min'_le _ _ hm
      omega
  have H : (range n).filter (fun i => h i = h 0) = range r := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    by_cases hi : i < n
    · rw [A i hi]
      omega
    omega
  have heq : cut n h = r := by rw [cut,H,card_range]
  rw [heq]
  refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,mem_Ico.mpr ⟨hrp,hrn⟩,?_⟩
  intro i hi
  have := v.drop 0 i (by omega) hi
  have := no_moves v e 0 i (by omega) hi
  have := A i hi
  split <;> omega

theorem shadow_iff {n r : ℕ} {h : State} (v : Valid n h) (e : choices n h = ∅)
    (hr : r ∈ Ico 1 n) : Shadow n h r ↔ cut n h = r := by
  obtain ⟨_,hc,H⟩ := terminal_shape v e
  rw [mem_Ico] at hc hr
  constructor
  · rintro ⟨x,hx⟩
    have h0 := hx 0 (by omega)
    have h1 := hx r hr.2
    have h2 := hx _ hc.2
    have := H r hr.2
    have := H _ hc.2
    have := H 0 (by omega)
    unfold room at h0 h1 h2
    split_ifs at * <;> omega
  · intro he
    refine ⟨-(depth h:ℤ),fun i hi => ?_⟩
    rw [room,H i hi,he]
    split <;> omega

end
end Clusteron
