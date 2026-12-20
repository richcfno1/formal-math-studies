import Moves

open Finset
namespace Clusteron
noncomputable section

def occupied (n : ℕ) (h : State) (x : ℤ) := ∃ i, i < n ∧ room h i = x

theorem room_key (h : State) (i : ℕ) : room h i = i - key h i := by
  unfold room key
  omega

theorem before_run {n a : ℕ} {h : State} {g : ℤ} (v : Valid n h)
    (ha : a < n) (ka : key h a = g) {i : ℕ}
    (hi : i < a) (hg : key h i ≠ g) : room h i < (a : ℤ)-g-1 := by
  have := v.ordered _ _ hi.le ha
  rw [room_key]
  omega

theorem after_run {n b : ℕ} {h : State} {g : ℤ} (v : Valid n h)
    (kb : key h b = g) {i : ℕ} (hi : i < n)
    (hb : b < i) (hg : key h i ≠ g) : (b : ℤ)-g+1 < room h i := by
  have := v.ordered _ _ hb.le hi
  rw [room_key]
  omega

theorem outside_run {n a b : ℕ} {h : State} {g : ℤ} (v : Valid n h)
    (hab : a ≤ b) (hb : b < n)
    (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b))
    {i : ℕ} (hi : i < n) (hg : key h i ≠ g) :
    room h i < (a : ℤ)-g-1 ∨ (b : ℤ)-g+1 < room h i := by
  have ha : a < n := by omega
  by_cases he : i < a
  · exact Or.inl (before_run v ha ((H _ ha).mpr ⟨le_rfl,hab⟩) he hg)
  have ht := H _ hi
  exact Or.inr (after_run v ((H _ hb).mpr ⟨hab,le_rfl⟩) hi (by omega) hg)

theorem new_room (h : State) (k i : ℕ) :
    room (move h k) i = if key h i = key h k then
      (if i ≤ k then room h i - 1 else room h i + 1) else room h i := by
  unfold room move
  split_ifs <;> omega

theorem occupied_inside {n a b : ℕ} {h : State} {g : ℤ} (hb : b < n)
    (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b))
    (x : ℤ) (hx : (a : ℤ)-g-1 < x) (hy : x < (b : ℤ)-g+1) :
    occupied n h x := by
  let i := (x+g).toNat
  have hi : a ≤ i ∧ i ≤ b := by unfold i; omega
  refine ⟨i,by omega,?_⟩
  rw [room_key,(H i (by omega)).mpr hi]
  unfold i
  omega

theorem occupied_shifted {n a b k : ℕ} {h : State} {g : ℤ} (hb : b < n)
    (H : ∀ i, i < n → (key h i = g ↔ a ≤ i ∧ i ≤ b))
    (hak : a ≤ k) (hkb : k < b) (hk : key h k = g) (x : ℤ)
    (hx : (a : ℤ)-g-1 ≤ x) (hy : x ≤ (b : ℤ)-g+1)
    (hne : x ≠ (k:ℤ)-g) (hne' : x ≠ (k:ℤ)+1-g) :
    occupied n (move h k) x := by
  let i := if x < (k:ℤ)-g then (x+g+1).toNat else (x+g-1).toNat
  have hi : a ≤ i ∧ i ≤ b := by unfold i; split <;> omega
  refine ⟨i,by omega,?_⟩
  rw [new_room,room_key,hk,(H i (by omega)).mpr hi]
  unfold i
  split_ifs <;> omega

/-- In the old room coordinates, the two destinations are empty,
all rooms strictly between them are full, and precisely the selected
two rooms are vacated. -/
theorem physical {n k : ℕ} {h : State} (v : Valid n h) (c : k ∈ choices n h) :
    ∃ L R : ℤ, L < room h k ∧ room h (k+1) < R ∧
      ¬occupied n h L ∧ ¬occupied n h R ∧
      (∀ x, L < x → x < R → occupied n h x) ∧
      ∀ x, occupied n (move h k) x ↔ x = L ∨ x = R ∨
        (occupied n h x ∧ x ≠ room h k ∧ x ≠ room h (k+1)) := by
  let g := key h k
  obtain ⟨hk,hg⟩ := choice_iff.mp c
  have hkg : key h k = g := rfl
  have hkg' : key h (k+1) = g := hg
  have hm : (block n h g).Nonempty := ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),hkg⟩⟩
  obtain ⟨a,b,hab,hb,H⟩ := block_bounds v hm
  have hak := ((H k (by omega)).mp hkg).1
  have hkb := ((H _ hk).mp hkg').2
  have outside := fun {i : ℕ} (hi : i < n) (he : key h i ≠ g) =>
    outside_run v hab hb H hi he
  let L := (a:ℤ)-g-1
  let R := (b:ℤ)-g+1
  have HE (x : ℤ) (hx : occupied n h x) : x ≠ L ∧ x ≠ R := by
    obtain ⟨i,hi,rfl⟩ := hx
    unfold L R
    by_cases he : key h i = g
    · have := (H _ hi).mp he
      rw [room_key]
      omega
    have := outside hi he
    omega
  refine ⟨L,R,?_,?_,fun h => (HE _ h).1 rfl,fun h => (HE _ h).2 rfl,
    occupied_inside hb H,?_⟩
  · rw [room_key]
    unfold L
    omega
  · rw [room_key]
    unfold R
    omega
  intro x
  rw [room_key,room_key h (k+1),hkg,hkg']
  unfold L R
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [new_room,hkg]
    by_cases he : key h i = g
    · rw [ite_eq_left he,room_key,he]
      have hs := (H _ hi).mp he
      split
      · by_cases he' : i = a
        · exact Or.inl (by omega)
        exact Or.inr (Or.inr ⟨occupied_inside hb H _ (by omega) (by omega),by omega,by omega⟩)
      · by_cases he' : i = b
        · exact Or.inr (Or.inl (by omega))
        exact Or.inr (Or.inr ⟨occupied_inside hb H _ (by omega) (by omega),by omega,by omega⟩)
    · rw [ite_eq_right he]
      have := outside hi he
      exact Or.inr (Or.inr ⟨⟨i,hi,rfl⟩,by omega,by omega⟩)
  · have hs := occupied_shifted hb H hak hkb hkg
    rintro (rfl|rfl|⟨⟨i,hi,rfl⟩,hx,hy⟩)
    · exact hs _ le_rfl (by omega) (by omega) (by omega)
    · exact hs _ (by omega) le_rfl (by omega) (by omega)
    by_cases he : key h i = g
    · have := (H _ hi).mp he
      exact hs _ (by rw [room_key];omega) (by rw [room_key];omega) hx (by simpa using hy)
    exact ⟨i,hi,by rw [new_room,hkg,ite_eq_right he]⟩

end
end Clusteron
