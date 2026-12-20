import Index

/-! An exact obstruction certificate for constructions using a single
star in every layer. -/
namespace Galaxy
open Finset
open scoped Classical
noncomputable section
variable {k a b c d q : ℕ}

theorem Pure.last (p : Pure k a b c d) (i : a ≤ q) (j : b ≤ q) (l : c ≤ q) :
    tri k ≤ tri q + d := by
  induction p with
  | zero => rw [tri_zero]; omega
  | A => exact (tri_mono.monotone (by omega : _ ≤ q)).trans (by omega)
  | B => exact (tri_mono.monotone (by omega : _ ≤ q)).trans (by omega)
  | C => exact (tri_mono.monotone (by omega : _ ≤ q)).trans (by omega)
  | D _ ih =>
    have := ih i j l
    rw [tri_step]
    omega

theorem exact_exception (m : 7 ≤ k) (s : a ≤ b) (t : b ≤ c) (u : c ≤ d)
    (e : a+b+c+d = tri k+1) : ¬ Pure k a b c d ↔ Small a b c := by
  refine ⟨stable m s t u e,?_⟩
  intro w f
  have x := f.last (s.trans t) t le_rfl
  unfold Small at w
  rcases w with w|w|w|w|w|w <;> obtain ⟨rfl,rfl,rfl⟩ := w <;>
    norm_num [tri,Nat.choose] at x e <;> omega

theorem two_not_enough (m : 3 ≤ k) : ¬ Pure k 2 2 2 (tri k-4) := by
  intro p
  have h := p.last (by decide : 2 ≤ 2) le_rfl le_rfl
  have : 6 ≤ tri k := tri_mono.monotone m
  rw [show tri 2 = 3 by rfl] at h
  omega

variable {V : Type}
inductive Single (side col : V → Bool) : Finset V → ℕ → Finset V → Prop where
  | nil {S} : Single side col S 0 ∅
  | step {S k E F} :
      F ⊆ S → #F = k+1 → Mono col F → Mono side F → Single side col (S \ F) k E →
      Embeds side E F → Single side col S (k+1) F

variable {side col : V → Bool} {S E F : Finset V}

theorem Single.chain (h : Single side col S k E) : Chain side col S k E := by
  induction h with
  | nil => exact .nil
  | step a b c _ _ d ih => exact .step a b c ih d

theorem Single.pack (h : Single side col S k E) :
    Pure k #(bin side col S false false) #(bin side col S false true)
      #(bin side col S true false) #(bin side col S true true) := by
  induction h with
  | nil => exact .zero
  | @step S k E F h q t r _ _ ih =>
    obtain ⟨i,x⟩ := t
    obtain ⟨p,y⟩ := r
    have z (j u : Bool) :
        #(bin side col S j u) = #(bin side col (S \ F) j u) +
          if j=i ∧ u=p then k+1 else 0 := by
      rw [← reduce side col h]
      congr 1
      split
      · have : bin side col F j u = F := by
          ext l
          rw [mem_bin]
          constructor
          · exact fun h => h.1
          · intro v
            have := x _ v
            have := y _ v
            exact ⟨v,by grind⟩
        rw [this,q]
      · rw [card_eq_zero]
        apply eq_empty_of_forall_notMem
        intro l v
        obtain ⟨n,c,d⟩ := mem_bin.mp v
        have := x _ n
        have := y _ n
        grind
    rw [z,z,z,z]
    cases i <;> cases p
    · simpa using ih.A
    · simpa using ih.B
    · simpa using ih.C
    · simpa using ih.D

theorem Shape.mono (p : Shape side F k 0) : Mono side F := by
  obtain ⟨i,_,e⟩ := p
  refine ⟨i,?_⟩
  intro x u
  by_contra t
  have a : side x = !i := by cases i <;> cases hx : side x <;> simp_all
  have := card_pos.mpr (show (piece side F (!i)).Nonempty from ⟨x,mem_filter.mpr ⟨u,a⟩⟩)
  omega

def Stars (side col : V → Bool) (S : Finset V) (k : ℕ) :=
  ∃ E, Single side col S k E ∧ Shape side E k 0

theorem stars_next (sub : F ⊆ S) (m : Mono col F) (q : Shape side F (k+1) 0)
    (p : Stars side col (S \ F) k) : Stars side col S (k+1) := by
  obtain ⟨E,r,s⟩ := p
  exact ⟨F,.step sub q.size m q.mono r (s.embeds q (Nat.le_succ _) le_rfl),q⟩

theorem Pure.stars (p : Pure k a b c d) (z : Counts side col S a b c d) : Stars side col S k := by
  induction p generalizing S with
  | zero => exact ⟨∅,.nil,false,by simp [piece],by simp [piece]⟩
  | @A k a b c d _ ih =>
    obtain ⟨r,s,t,w⟩ := z
    obtain ⟨F,sub,m,p,q⟩ := choose_layer false false (side := side) (col := col) (S := S)
      (u := k+1) (v := 0) (by rw [r]; omega) (Nat.zero_le _)
    apply stars_next sub m p
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩
  | @B k a b c d _ ih =>
    obtain ⟨r,s,t,w⟩ := z
    obtain ⟨F,sub,m,p,q⟩ := choose_layer false true (side := side) (col := col) (S := S)
      (u := k+1) (v := 0) (by rw [s]; omega) (Nat.zero_le _)
    apply stars_next sub m p
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩
  | @C k a b c d _ ih =>
    obtain ⟨r,s,t,w⟩ := z
    obtain ⟨F,sub,m,p,q⟩ := choose_layer true false (side := side) (col := col) (S := S)
      (u := k+1) (v := 0) (by rw [t]; omega) (Nat.zero_le _)
    apply stars_next sub m p
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩
  | @D k a b c d _ ih =>
    obtain ⟨r,s,t,w⟩ := z
    obtain ⟨F,sub,m,p,q⟩ := choose_layer true true (side := side) (col := col) (S := S)
      (u := k+1) (v := 0) (by rw [w]; omega) (Nat.zero_le _)
    apply stars_next sub m p
    apply ih
    have l₁ := q false false
    have l₂ := q false true
    have l₃ := q true false
    have l₄ := q true true
    simp [r,s,t,w] at l₁ l₂ l₃ l₄
    exact ⟨l₁,l₂,l₃,l₄⟩

theorem packed_iff (z : Counts side col S a b c d) :
    Pure k a b c d ↔ ∃ E, Single side col S k E := by
  refine ⟨fun p => ?_,?_⟩
  · obtain ⟨E,r,_⟩ := p.stars z
    exact ⟨_,r⟩
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := z
    rintro ⟨_,p⟩
    exact p.pack

end
end Galaxy
