import UTCapacity

/-! # A sharp extremal principle for a fixed multiset of child sizes -/

namespace TreeD
open Finset
variable {n : ℕ} {s : Stock} {T U : Schedule}

theorem product_tie {a b c d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : a ≤ b) (g : c ≤ d) : a*c ≤ b*d ∧ (a*c = b*d ↔ a=b ∧ c=d) := by
  refine ⟨Nat.mul_le_mul h g,⟨fun e => ⟨?_,?_⟩,fun ⟨e,f⟩ => by rw [e,f]⟩⟩
  · exact h.eq_of_not_lt fun l => (Nat.mul_lt_mul_of_lt_of_le l g hd).ne e
  · exact g.eq_of_not_lt fun l =>
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l ha) (Nat.mul_le_mul_right _ h)).ne e

theorem capacity (h : legal s T) (hs : ∀ p ∈ T, p.1+p.2 ≤ n) :
    weight s T * ties T * pot n (endStock s T) ≤ pot n (supply s T) ∧
    (weight s T * ties T * pot n (endStock s T) = pot n (supply s T) ↔ Early T) := by
  induction T generalizing s with
  | nil =>
    have h : supply s [] = s := by funext; simp [supply,births]
    simp [weight,ties,endStock,h,Early]
  | cons p T ih =>
    rw [legal] at h
    obtain ⟨hp,hs'⟩ := List.forall_mem_cons.mp hs
    obtain ⟨h1,h2⟩ := ih h.2 hs'
    obtain ⟨h3,h4⟩ := reserve_factor h.1 (ordered_all h.2)
    have h5 := product_tie (a := factor s p) (Nat.mul_pos (Nat.choose_pos h.1.2.1) (Nat.choose_pos h.1.2.2))
      (pot_pos _ _) h3 h1
    have h6 : 0 < symmetry p := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hx : weight s (p::T) * ties (p::T) * pot n (endStock s (p::T)) =
        symmetry p * (factor s p * (weight (step s p) T * ties T * pot n (endStock (step s p) T))) := by
      rw [weight,show ties (p::T) = symmetry p * ties T from rfl,endStock]
      ring
    have hy : pot n (supply s (p::T)) = symmetry p *
        (factor (supply s (p::T)) p * pot n (supply (step s p) T)) := by
      rw [← debit_factor h.1 hp T]
      ring
    rw [hx,hy,Nat.mul_le_mul_left_iff h6,Nat.mul_right_inj h6.ne',h5.2,h2,h4,early_head]
    exact ⟨h5.1,Iff.rfl⟩

theorem full_capacity (h : Complete n T) :
    weight blank T * ties T ≤ pot n (births T) ∧
    (weight blank T * ties T = pot n (births T) ↔ Early T) := by
  have ht := capacity h.2.1 h.2.2.2
  have he : pot n (stack n 1) = 1 := by
    apply prod_eq_one
    intro z _
    unfold stack
    split <;> rfl
  have hb : supply blank T = births T := by funext; simp [supply,blank]
  rwa [h.2.2.1,he,hb,mul_one] at ht

theorem optimum (h : Complete n T) (g : Complete n U) (hp : T.Perm U) (he : Early U) :
    weight blank T ≤ weight blank U ∧ (weight blank T = weight blank U ↔ Early T) := by
  obtain ⟨ha,hb⟩ := full_capacity h
  have hc := (full_capacity g).2.mpr he
  have ht : ties T = ties U := (hp.map symmetry).prod_eq
  have hm : births T = births U := funext fun z => (hp.map (fun p => make p z)).sum_eq
  rw [← ht,← hm] at hc
  rw [← hc,Nat.mul_le_mul_right_iff (ties_pos _)] at ha
  rw [← hc,Nat.mul_left_inj (ties_pos _).ne'] at hb
  exact ⟨ha,hb⟩

theorem maximize (x : Ranked n) : ∃ y : Ranked n, y.schedule = reorder x.schedule ∧
    ∀ z : Ranked n, z.schedule.Perm x.schedule →
      ambiguity z ≤ ambiguity y ∧ (ambiguity z = ambiguity y ↔ Early z.schedule) := by
  have hc := reorder_complete x.complete
  obtain ⟨D,hD⟩ := realization hc
  refine ⟨⟨_,D,hc,hD⟩,rfl,?_⟩
  intro z hz
  rw [formula,formula]
  exact optimum z.complete hc (hz.trans (reorder_perm _).symm)
    (reorder_early (ordered_all x.complete.2.1))

end TreeD
