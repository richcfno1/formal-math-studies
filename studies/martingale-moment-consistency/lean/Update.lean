import Envelope

noncomputable section
open Finset
namespace MomentPath

open scoped Classical
variable {p q : Law} {b B t : ℝ}

def cutoff (p : Law) (b B : ℝ) :=
  if h : ∃ t, 0 < t ∧ t ≤ 1 ∧ cost p (b - p abs) t = B then h.choose else 1

def share (p : Law) (b B : ℝ) := (b - p abs) / p (room (cutoff p b B))

def nextLaw (p : Law) (b B : ℝ) :=
  if B = p sq then p else run p (spread (cutoff p b B) (share p b B))

def Pass (p : Law) (b B : ℝ) : Prop :=
  p abs ≤ b ∧ B ≤ b ∧
  ((B = p sq ∧ b = p abs) ∨ (p sq < B ∧ b - p abs ≤ p (room (cutoff p b B))))

theorem cutoff_spec (hp : Dist p) (hb : B ≤ b) (hB : p sq < B) :
    0 < cutoff p b B ∧ cutoff p b B ≤ 1 ∧ cost p (b - p abs) (cutoff p b B) = B := by
  have e := root_exists (d := b - p abs) hp hB (by linarith)
  rw [cutoff, dite_eq_left e]
  exact e.choose_spec

theorem pass_of_gate (hp : Dist p) (g : Gate p b B) : Pass p b B := by
  refine ⟨g.1,g.2.1,?_⟩
  have h := g.lower hp
  by_cases d : p sq < B
  · have e := cutoff_spec hp g.2.1 d
    exact Or.inr ⟨d,capacity hp g e.1 e.2.2⟩
  exact Or.inl ⟨by nlinarith [sq_nonneg (b - p abs)],by nlinarith [g.1]⟩

theorem share_spec (hp : Dist p) (l : p abs ≤ b) (h : b - p abs ≤ p (room (cutoff p b B))) :
    0 ≤ share p b B ∧ share p b B ≤ 1 ∧
    share p b B * p (room (cutoff p b B)) = b - p abs := by
  have a : 0 ≤ p (room (cutoff p b B)) := hp.pos _ fun x _ => le_max_right _ _
  unfold share
  rcases a.eq_or_lt with e|e
  · rw [← e, show b - p abs = 0 by linarith]
    norm_num
  exact ⟨div_nonneg (sub_nonneg.mpr l) a, (div_le_one e).mpr h, div_mul_cancel₀ _ e.ne'⟩

theorem update (hp : Dist p) (h : Pass p b B) :
    Link p (nextLaw p b B) ∧ nextLaw p b B abs = b ∧ nextLaw p b B sq = B := by
  rcases h with ⟨l,u,⟨e,f⟩|⟨e,f⟩⟩
  · rw [nextLaw, ite_eq_left e]
    exact ⟨stay p, f.symm, e.symm⟩
  rw [nextLaw, ite_eq_right e.ne']
  have c := cutoff_spec hp u e
  have a := share_spec hp l f
  have r := spread_moments c.1 a.2.2
  exact ⟨⟨_, spread_valid c.1 c.2.1 a.1 a.2.1, rfl⟩, r.1, r.2.trans c.2.2⟩

theorem pass_iff_gate (hp : Dist p) : Pass p b B ↔ Gate p b B := by
  refine ⟨fun h => ?_, pass_of_gate hp⟩
  obtain ⟨l,a,d⟩ := update hp h
  have e := gate_of_comparison (l.dist hp) (l.dominates hp) (l.first hp)
  rwa [a,d] at e

theorem next_minimal (hp : Dist p) (h : Pass p b B) (hq : Dist q)
    (d : Dominates p q) (l : q abs = b) (u : q sq = B) : Dominates (nextLaw p b B) q := by
  obtain ⟨_,a,f⟩ := update hp h
  rw [nextLaw] at a f ⊢
  by_cases e : B = p sq
  · simpa [e]
  simp only [e, ↓reduceIte] at a f ⊢
  have m : p sq < B := (h.2.2.resolve_left (fun w => e w.1)).1
  exact minimal hq d (cutoff_spec hp h.2.1 m).1 _ (a.trans l.symm) (f.trans u.symm)

theorem one_step (hp : Dist p) :
    (∃ q, Link p q ∧ q abs = b ∧ q sq = B) ↔ Pass p b B := by
  refine ⟨?_,fun h => ⟨_,update hp h⟩⟩
  rintro ⟨q,l,rfl,rfl⟩
  exact pass_of_gate hp (gate_of_comparison (l.dist hp) (l.dominates hp) (l.first hp))

end MomentPath
