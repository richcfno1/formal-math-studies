import Count

/-! # Uniform families with a distinguished set of columns -/

namespace TracePower
open Finset
variable {ι : Type} [DecidableEq ι]

def projectedRow (F : Finset (Finset ι)) (S : Finset ι) (x : ↥F) : Finset ↥S :=
  x.val.subtype (· ∈ S)

def traces (F : Finset (Finset ι)) (S : Finset ι) : Finset (Finset ↥S) :=
  univ.image (projectedRow F S)

theorem traces_le (F : Finset (Finset ι)) (S : Finset ι) :
    (traces F S).card ≤ F.card :=
  card_image_le.trans (by simp)

theorem trace_closed (F : Finset (Finset ι)) (S : Finset ι) (hc : Closed F) :
    Closed (traces F S) := by
  intro U hU V hV
  obtain ⟨x,_,rfl⟩ := mem_image.mp hU
  obtain ⟨y,_,rfl⟩ := mem_image.mp hV
  refine mem_image.mpr ⟨⟨x.val ∩ y.val,hc _ x.property _ y.property⟩,mem_univ _,?_⟩
  ext i
  simp [projectedRow]

def half (F : Finset (Finset ι)) (S : Finset ι) : Prop :=
  ∀ i ∈ S, 2 * (F.filter fun x => i ∈ x).card = F.card

def overlap (F : Finset (Finset ι)) (i j : ι) : ℕ :=
  (F.filter fun x => i ∈ x ∧ j ∈ x).card

def small (F : Finset (Finset ι)) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 4 * overlap F i j ≤ F.card

omit [DecidableEq ι] in
theorem count_rows (F : Finset (Finset ι)) (p : Finset ι → Prop) [DecidablePred p] :
    (univ.filter fun x : ↥F => p x.val).card = (F.filter p).card := by
  rw [card_filter, card_filter]
  exact (sum_subtype F (p := fun x => x ∈ F) (fun _ => Iff.rfl)
    (fun x => if p x then 1 else 0)).symm

theorem trace_balanced (F : Finset (Finset ι)) (S : Finset ι) (hb : half F S) :
    Balanced (projectedRow F S) := by
  intro i
  simp only [mass, singleton_subset_iff, projectedRow, mem_subtype, Fintype.card_coe]
  rw [count_rows F (fun x => i.val ∈ x)]
  exact hb _ i.property

theorem trace_small (F : Finset (Finset ι)) (S : Finset ι) (hp : small F S) :
    PairBound (projectedRow F S) := by
  intro i j h
  simp only [mass, insert_subset_iff, singleton_subset_iff, projectedRow,
    mem_subtype, Fintype.card_coe]
  rw [count_rows F (fun x => i.val ∈ x ∧ j.val ∈ x)]
  exact hp _ i.property _ j.property (fun he => h (Subtype.ext he))

theorem uniform_bound (F : Finset (Finset ι)) (S : Finset ι)
    (hne : F.Nonempty) (hc : Closed F) (hb : half F S) (hp : small F S)
    (r : ℕ) (hr : 0 < r) :
    (2^r + S.card)^r ≤ (traces F S).card * (2^r)^r := by
  let _ : Nonempty ↥F := hne.to_subtype
  have h := trace_bound (traces F S) (trace_closed F S hc)
    (projectedRow F S) (fun x => mem_image_of_mem _ (mem_univ x))
    (trace_balanced F S hb) (trace_small F S hp) r hr
  simpa only [Fintype.card_coe] using h

theorem uniform_gap (F : Finset (Finset ι)) (S : Finset ι)
    (hne : F.Nonempty) (hc : Closed F) (hb : half F S) (hp : small F S)
    (r : ℕ) (hr : 0 < r) (hn : 4^r ≤ S.card) :
    2^(r*r) < (traces F S).card := by
  have hpos : 0 < 2^r := Nat.pow_pos (by decide)
  have h : 4^r < 2^r + S.card := by omega
  have ht := (Nat.pow_lt_pow_left h hr.ne').trans_le (uniform_bound F S hne hc hb hp r hr)
  have he : (4^r)^r = 2^(r*r) * (2^r)^r := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow, mul_pow, pow_mul]
  rw [he] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem high_pair (F : Finset (Finset ι)) (S : Finset ι)
    (hne : F.Nonempty) (hc : Closed F) (hb : half F S)
    (r : ℕ) (hr : 0 < r) (hn : 4^r ≤ S.card) (hm : F.card ≤ 2^(r*r)) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ F.card < 4 * overlap F i j := by
  by_contra h
  have hp : small F S := by
    intro i hi j hj hij
    exact Nat.le_of_not_lt fun hl => h ⟨i,hi,j,hj,hij,hl⟩
  exact (not_lt_of_ge ((traces_le F S).trans hm)) (uniform_gap F S hne hc hb hp r hr hn)

/-- Four equally likely rows on three points. The sample image need not
be closed. Its closure adds just the empty row. -/
def parity (x : Fin 4) : Finset (Fin 3) :=
  if x = 0 then univ else {⟨x.val-1, by omega⟩}

def parityTrace : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}, univ}

theorem parity_example : Balanced parity ∧ PairBound parity ∧ Closed parityTrace ∧
    (∀ x, parity x ∈ parityTrace) ∧ parityTrace.card = 5 := by
  unfold Balanced PairBound Closed
  decide +kernel

end TracePower
