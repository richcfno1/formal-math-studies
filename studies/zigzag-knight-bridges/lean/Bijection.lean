import Encoding

open Finset
namespace Zigzag
noncomputable section

def encode (i : ℕ) (d : ℕ → Move) : Mask :=
  (decide (i = 0 ∨ 0 < (d 0).2),
   (range (a i)).filter fun j => (d (2*j)).1 = 2,
   (range (b i)).filter fun j => (d (2*j+1)).1 = 2)

theorem step_long (e : Bool) (A : Finset ℕ) (j : ℕ) :
    (step e A j).1 = 2 ↔ j ∈ A := by
  unfold step
  split <;> simp_all

theorem recode {p : Mask} {n i : ℕ} {d : ℕ → Move}
    (hp : p ∈ paths n i) (h : ∀ k < i, decode p k = d k) :
    p = encode i d := by
  obtain ⟨he,hx,hy,_⟩ := paths_iff.mp hp
  apply Prod.ext
  · change p.1 = decide _
    by_cases hi : i = 0
    · simpa [signs,hi] using he
    rw [← h 0 (by omega)]
    have H := (moves p 0).2
    simp [hi,H,direction]
  apply Prod.ext
  · ext j
    simp only [encode,mem_filter,mem_range]
    by_cases hj : j < a i
    · rw [← h (2*j) (by unfold a at hj; omega),decode_even,step_long]
      simp [hj]
    · exact iff_of_false (fun hh => hj (mem_range.mp (hx hh))) (fun hh => hj hh.1)
  · ext j
    simp only [encode,mem_filter,mem_range]
    by_cases hj : j < b i
    · rw [← h (2*j+1) (by unfold b at hj; omega),decode_odd,step_long]
      simp [hj]
    · exact iff_of_false (fun hh => hj (mem_range.mp (hy hh))) (fun hh => hj hh.1)

theorem knight_ext {u v : Move} (hu : knight u) (hv : knight v)
    (hw : u.1 = 2 ↔ v.1 = 2) (hh : 0 < u.2 ↔ 0 < v.2) : u = v := by
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;> grind

theorem decode_encode {n i : ℕ} {d : ℕ → Move} (hd : Walk n i d) (k : ℕ) (hk : k < i) :
    decode (encode i d) k = d k := by
  apply knight_ext (moves _ _).1 (hd.1 k hk)
  · rcases show (∃ j, k = 2*j) ∨ (∃ j, k = 2*j+1) by
      by_cases h : k%2 = 0
      · exact Or.inl ⟨k/2,by omega⟩
      · exact Or.inr ⟨k/2,by omega⟩ with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [decode_even,step_long]
      simp [encode,show j < a i by unfold a; omega]
    · rw [decode_odd,step_long]
      simp [encode,show j < b i by unfold b; omega]
  · rw [(moves _ _).2]
    induction k with
    | zero => simp [encode,direction,show i ≠ 0 by omega]
    | succ k ih =>
      have h := ih (by omega)
      rw [directions _ k,hd.2.1 _ hk] at h
      simp at h
      simpa using not_congr h

theorem encode_mem {n i : ℕ} {d : ℕ → Move} (hd : Walk n i d) :
    encode i d ∈ paths n i := by
  have hx : (encode i d).2.1 ⊆ range (a i) := filter_subset _ _
  have hy : (encode i d).2.2 ⊆ range (b i) := filter_subset _ _
  have he : (encode i d).1 ∈ signs i := by
    by_cases hi : i = 0
    · simp [encode,signs,hi]
    unfold signs
    rw [ite_eq_right hi]
    cases (encode i d).1 <;> simp
  rw [paths,mem_filter,mem_product,mem_product,mem_powerset,mem_powerset]
  refine ⟨⟨he,hx,hy⟩,?_,?_⟩
  · rw [← (endpoint hx hy).1,← hd.2.2.1]
    exact sum_congr rfl fun j hj => by rw [decode_encode hd j (mem_range.mp hj)]
  · rw [← (endpoint hx hy).2,← hd.2.2.2]
    exact sum_congr rfl fun j hj => by rw [decode_encode hd j (mem_range.mp hj)]

theorem path_iff (n i : ℕ) (d : ℕ → Move) :
    Walk n i d ↔ ∃! p, p ∈ paths n i ∧ ∀ k < i, decode p k = d k := by
  constructor
  · exact fun h => ⟨_,⟨encode_mem h,decode_encode h⟩,fun _ hp => recode hp.1 hp.2⟩
  · rintro ⟨p,⟨hp,h⟩,_⟩
    obtain ⟨hu,hv,hw,hy⟩ := walk_of_mem hp
    refine ⟨fun j hj => by rw [← h _ hj]; exact hu _ hj,?_,?_,?_⟩
    · intro j hj
      rw [← h j (by omega),← h _ hj]
      exact hv _ hj
    · exact (sum_congr rfl fun j hj => by rw [← h j (mem_range.mp hj)]).trans hw
    · exact (sum_congr rfl fun j hj => by rw [← h j (mem_range.mp hj)]).trans hy

end
end Zigzag
