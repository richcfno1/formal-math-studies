import Chain

/-! Consecutive contacts determine every minimum cover of an even-length chain. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

def Cover (last s m : ℕ) (H : Finset ℕ) : Prop :=
  ∀ i, s ≤ i → i < s+2*m → Hits H (segment last i)

def pins (s : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | m+1 => insert (6*s+7) (pins (s+2) m)

theorem pin_mem {s m t : ℕ} :
    t ∈ pins s m ↔ ∃ r, r < m ∧ t = 6*(s+2*r)+7 := by
  induction m generalizing s with
  | zero => simp [pins]
  | succ m ih =>
    rw [pins,mem_insert,ih]
    constructor
    · rintro (a|⟨r,l,e⟩)
      · exact ⟨0,by omega,by omega⟩
      exact ⟨r+1,by omega,by omega⟩
    rintro ⟨r,l,e⟩
    cases r with
    | zero => left; omega
    | succ r => right; exact ⟨r,by omega,by omega⟩

theorem pin_size (s m : ℕ) : (pins s m).card = m := by
  induction m generalizing s with
  | zero => simp [pins]
  | succ m ih =>
    have ne : 6*s+7 ∉ pins (s+2) m := by
      intro h
      obtain ⟨r,_,e⟩ := pin_mem.mp h
      omega
    rw [pins,card_insert_of_notMem ne,ih]

theorem pins_cover (last s m : ℕ) : Cover last s m (pins s m) := by
  intro i lo hi
  let r := (i-s)/2
  have l : r < m := by unfold r; omega
  have e : i = s+2*r ∨ i = s+2*r+1 := by unfold r; omega
  refine ⟨6*(s+2*r)+7,pin_mem.mpr ⟨r,l,rfl⟩,?_⟩
  simp only [segment,mem_Icc]
  split_ifs <;> omega

theorem cover_unique {last s m : ℕ} (h : Cover last s m H) (bound : s+2*m ≤ last+1) (le : H.card ≤ m) :
    H = pins s m := by
  induction m generalizing H s with
  | zero => simpa [pins] using le
  | succ m ih =>
    obtain ⟨t,ht,hs⟩ := h s le_rfl (by omega)
    have remain : Cover last (s+2) m (H.erase t) := by
      intro i lo hi
      obtain ⟨u,hu,ui⟩ := h i (by omega) (by omega)
      refine ⟨u,mem_erase.mpr ⟨?_,hu⟩,ui⟩
      simp only [segment,mem_Icc] at ui hs
      split_ifs at ui hs <;> omega
    have e := ih remain (by omega) (by rw [card_erase_of_mem ht]; omega)
    obtain ⟨u,hu,ui⟩ := h (s+1) (by omega) (by omega)
    have ut : u = t := by
      by_contra ne
      have m' : u ∈ H.erase t := mem_erase.mpr ⟨ne,hu⟩
      rw [e] at m'
      obtain ⟨r,_,eq⟩ := pin_mem.mp m'
      simp only [segment,mem_Icc] at ui
      split_ifs at ui <;> omega
    have pin : t = 6*s+7 := by
      have l : 6*(s+1)+1 ≤ u := by
        simpa [segment] using (mem_Icc.mp ui).1
      have r : t ≤ 6*s+7 := by
        have v : s ≠ last := by omega
        simpa [segment,v] using (mem_Icc.mp hs).2
      omega
    rw [pins,← e,← pin,insert_erase ht]

theorem cover_bound {last s m : ℕ} (h : Cover last s m H) (bound : s+2*m ≤ last+1) : m ≤ H.card := by
  by_contra! e
  have he := cover_unique h bound e.le
  rw [he,pin_size] at e
  omega

end Outage
