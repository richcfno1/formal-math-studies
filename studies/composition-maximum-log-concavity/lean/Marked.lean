import PolynomialCount

namespace FixedParts

/-- Prefix and suffix obtained by deleting a last maximum q+1 in position i,
    numbering positions from zero. -/
def marked (n k q i : ℕ) : Finset (List ℕ × List ℕ) :=
  (words (caps n q i) ((k:ℤ)-q-1)).image (fun L => (L.take i, L.drop i))

theorem term_card (n k q i : ℕ) : (marked n k q i).card = term n k q i := by
  rw [marked,Finset.card_image_of_injective,words_card]
  · rfl
  intro L M h
  have p : L.take i = M.take i := (Prod.mk.inj h).1
  have q : L.drop i = M.drop i := (Prod.mk.inj h).2
  exact (List.take_append_drop i L).symm.trans
    ((congrArg₂ List.append p q).trans (List.take_append_drop i M))

theorem fits_append (A B L R : List ℕ) (h : L.length = A.length) :
    Fits (L++R) (A++B) ↔ Fits L A ∧ Fits R B := by
  induction L generalizing A with
  | nil =>
    have : A=[] := by simpa using h.symm
    rw [this,List.nil_append,List.nil_append]
    exact ⟨fun p => ⟨List.Forall₂.nil,p⟩, fun p => p.2⟩
  | cons l L ih =>
    cases A with
    | nil => simp at h
    | cons a A =>
      have hh := ih A (by simpa using h)
      unfold Fits at hh ⊢
      rw [List.cons_append,List.cons_append,List.forall₂_cons,List.forall₂_cons,hh]
      simp only [and_assoc]

theorem marked_spec {i n : ℕ} (hi : i < n) (L R : List ℕ) (k q : ℕ) :
    (L,R) ∈ marked n k q i ↔
      L.length = i ∧ R.length = n-1-i ∧ L.sum + (q+1) + R.sum = k ∧
      (∀ a ∈ L, 0 < a ∧ a ≤ q+1) ∧ (∀ b ∈ R, 0 < b ∧ b < q+1) := by
  rw [marked,Finset.mem_image]
  have helper (h : L.length=i) :
      Fits (L++R) (caps n q i) ↔
      (L.length=i ∧ ∀ a ∈ L, 0 < a ∧ a ≤ q+1) ∧
      (R.length=n-1-i ∧ ∀ b ∈ R, 0 < b ∧ b < q+1) := by
    rw [caps, fits_append _ _ _ _ (by simpa),fits_const,fits_const]
    simp only [Nat.lt_succ_iff]
  constructor
  · rintro ⟨M,hm,h⟩
    rw [words_spec] at hm
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    have len : M.length = n-1 := by
      have len := List.Forall₂.length_eq hm.1
      simp [caps] at len
      omega
    have l : L.length=i := by
      rw [← hl,List.length_take,len]
      omega
    have e : M=L++R := by rw [← hl,← hr,List.take_append_drop]
    rw [e,helper l,List.sum_append] at hm
    exact ⟨l,hm.1.2.1,by omega,hm.1.1.2,hm.1.2.2⟩
  rintro ⟨l,r,s,h1,h2⟩
  refine ⟨L++R,(words_spec _ _ _).mpr ⟨(helper l).mpr ⟨⟨l,h1⟩,⟨r,h2⟩⟩,?_⟩,?_⟩
  · rw [List.sum_append]; omega
  rw [← l]
  simp

theorem weighted_card (w : ℕ → ℕ) (n k q : ℕ) :
    (∑ i ∈ Finset.range n, w i * (marked n k q i).card) = weighted w n k q := by
  simp only [term_card,weighted]

end FixedParts
