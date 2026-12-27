import Residues

namespace IdealWidth
open Finset
open scoped Classical

variable {d : ℕ} {S I : Set ℕ}

theorem genus_sum (h : TailClosed d I) : genus I = wt (coords d I) := by
  let α := (i : Fin d) × Fin (coords d I i)
  let f (x : α) : ↥(Iᶜ : Set ℕ) :=
    ⟨code x.1 x.2,fun hn => Nat.not_le_of_lt x.2.isLt ((mem_code h).mp hn)⟩
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ he
      obtain ⟨rfl,hv⟩ := code_inj (show code i a = code j b from congrArg Subtype.val he)
      rw [Fin.ext hv]
    · rintro ⟨n,hn⟩
      rcases decompose d n with hd | ⟨i,a,rfl⟩
      · exact (hn (multiple_mem h hd)).elim
      · have ha := lt_of_not_ge fun he => hn ((mem_code h).mpr he)
        exact ⟨⟨i,⟨a,ha⟩⟩,rfl⟩
  have he := Nat.card_congr (Equiv.ofBijective f hb)
  rw [Nat.card_eq_fintype_card] at he
  unfold genus wt
  change Nat.card (↥(Iᶜ : Set ℕ)) = _
  rw [← he]
  simp [α,Fintype.card_sigma]

/-- A threshold table gives a unique set with closure under the multiplicity. -/
def expand (x : Vec (Fin d)) : Set ℕ :=
  {n | (d+1) ∣ n ∨ ∃ i : Fin d, ∃ a, x i ≤ a ∧ code i a = n}

theorem expand_code (x : Vec (Fin d)) (i : Fin d) (a : ℕ) :
    code i a ∈ expand x ↔ x i ≤ a := by
  constructor
  · rintro (h | ⟨j,b,hb,he⟩)
    · have := Nat.mod_eq_zero_of_dvd h
      rw [code_mod] at this
      omega
    · obtain ⟨rfl,rfl⟩ := code_inj he
      exact hb
  · exact fun h => Or.inr ⟨i,a,h,rfl⟩

theorem coord_le_sum (k : Vec (Fin d)) (i : Fin d) : k i ≤ wt k :=
  single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem eventually_in (x : Vec (Fin d)) (n : ℕ) (hn : (d+1)*wt x ≤ n) : n ∈ expand x := by
  rcases decompose d n with ha | ⟨i,a,rfl⟩
  · exact Or.inl ha
  · rw [expand_code]
    have hc : wt x ≤ a := by
      by_contra! hl
      have hm := Nat.mul_le_mul_left (d+1) (show a+1 ≤ wt x from hl)
      rw [Nat.mul_succ] at hm
      unfold code at hn
      omega
    exact (coord_le_sum x i).trans hc

theorem expand_step (x : Vec (Fin d)) {a b : ℕ} (ha : a ∈ expand x)
    (hb : (d+1) ∣ b) : a+b ∈ expand x := by
  rcases ha with ha | ⟨i,t,ht,rfl⟩
  · exact Or.inl (Nat.dvd_add ha hb)
  · obtain ⟨q,rfl⟩ := hb
    rw [show code i t+(d+1)*q = code i (t+q) by simp only [code,Nat.mul_add]; omega,
      expand_code]
    omega

theorem expand_closed (x : Vec (Fin d)) : TailClosed d (expand x) :=
  ⟨Or.inl (dvd_zero _),fun _ ha => expand_step x ha (dvd_refl _),_,eventually_in x⟩

theorem expand_exact (x : Vec (Fin d)) : coords d (expand x) = x := by
  funext i
  apply le_antisymm
  · exact (mem_code (expand_closed x)).mp ((expand_code x i _).mpr le_rfl)
  · exact (expand_code x i _).mp (at_coord (expand_closed x) i)

theorem expand_inverse (h : TailClosed d I) : expand (coords d I) = I :=
  coord_inj (expand_closed _) h (expand_exact _)

end IdealWidth
