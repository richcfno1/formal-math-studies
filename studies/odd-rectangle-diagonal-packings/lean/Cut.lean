import Board
open Finset
namespace OddGrids
open scoped Classical
noncomputable section

def Precedes (m : Prop) (a b : Point) : Prop :=
  a.2 ≤ b.2 ∧ (m → a.1 ≤ b.1) ∧ (¬m → b.1 ≤ a.1)

def Slice (m : Prop) (c : Finset Point) : Prop :=
  ∀ a ∈ c, ∀ b ∈ c, Precedes m a b → a=b

def live (w h : ℤ) (E : Finset Segment) :=
  (grid w h).filter fun p => ∀ e ∈ E, src e=p → dst e≠p

def ideal (m : Prop) (c : Finset Point) (p : Point) :=
  ∃ q ∈ c, Precedes m p q

def front (m : Prop) (c : Finset Point) (e : Segment) :=
  if ideal m c (dst e) then src e else dst e

variable {w h : ℤ} {m : Prop} {c : Finset Point} {E : Finset Segment}

theorem enters {e : Segment} (u : Diagonal w h e) (b : red e ↔ m) :
    Precedes m (src e) (dst e) := by
  have h := u.ordered
  split at h <;> unfold Precedes <;> tauto

theorem Precedes.trans {a b c : Point} (h : Precedes m a b) (k : Precedes m b c) :
    Precedes m a c := by
  unfold Precedes at *
  grind

theorem closed {p q : Point} (e : Precedes m p q) (b : ideal m c q) : ideal m c p := by
  obtain ⟨z,hz,u⟩ := b
  exact ⟨z,hz,e.trans u⟩

theorem nonloop (p : Point) (hp : p ∈ c) : ideal m c p := by
  exact ⟨p,hp,by simp [Precedes]⟩

theorem separated (sel : Selection w h E) (he : ∀ e ∈ E, red e ↔ m)
    (hc : c ⊆ live w h E) (hd : Slice m c) :
    E.card ≤ ((grid w h) \ c).card := by
  apply card_le_card_of_injOn (front m c)
  · intro e u
    have a := sel.unit e u
    have b := enters a (he e u)
    change front m c e ∈ grid w h \ c
    unfold front
    rw [mem_sdiff]
    split
    · rename_i lt
      refine ⟨shrink a.1,fun sp => ?_⟩
      obtain ⟨q,hq,f⟩ := lt
      have eq := hd _ sp q hq (b.trans f)
      subst q
      have v := (mem_filter.mp (hc sp)).2 e u rfl
      by_cases hm : m <;> apply v <;> apply Prod.ext <;> unfold Precedes at b f <;> grind
    · exact ⟨shrink a.2.1,fun dp => by exact ‹¬ideal m c (dst e)› (nonloop _ dp)⟩
  · intro e u d v q
    have a := sel.unit e u
    have b := sel.unit d v
    have h1 := he e u
    have h2 := he d v
    have same := h1.trans h2.symm
    unfold front at q
    split at q <;> split at q
    · exact sel.ends e u d v (.inl (sameSource a b same q))
    · rename_i t p
      exact (p (q ▸ closed (enters a h1) t)).elim
    · rename_i p t
      exact (p (q.symm ▸ closed (enters b h2) t)).elim
    · exact sel.ends e u d v (.inr (.inr (.inr (sameTarget a b same q))))

theorem lost (hw : 0 ≤ w) (hh : 0 ≤ h)
    (sel : Selection w h E) (he : ∀ e ∈ E, red e ↔ m)
    (hc : c ⊆ live w h E) (hd : Slice m c) :
    (c.card : ℤ) ≤ w*h - E.card := by
  have sub : c ⊆ grid w h := hc.trans (filter_subset _ _)
  have a := separated sel he hc hd
  have b := card_le_card sub
  rw [card_sdiff_of_subset sub] at a
  rw [← area hw hh]
  omega

end
end OddGrids
