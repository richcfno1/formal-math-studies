import Update

noncomputable section
open Finset
namespace MomentPath

abbrev History := List (ℝ × ℝ)

def Reach (p : Law) : History → Law → Prop
  | [], q => q = p
  | (b,B) :: tail, q => ∃ r, Link p r ∧ r abs = b ∧ r sq = B ∧ Reach r tail q

def Accept (p : Law) : History → Prop
  | [] => True
  | (b,B) :: tail => Pass p b B ∧ Accept (nextLaw p b B) tail

def output (p : Law) : History → Law
  | [] => p
  | (b,B) :: tail => output (nextLaw p b B) tail

variable {p q r : Law} {xs ys : History}

theorem sound (hp : Dist p) (a : Accept p xs) : Reach p xs (output p xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons h tail ih =>
    obtain ⟨b,B⟩ := h
    rw [Accept] at a
    obtain ⟨l,f,g⟩ := update hp a.1
    exact ⟨_,l,f,g,ih (l.dist hp) a.2⟩

theorem greedy (hp : Dist p) (hq : Dist q) (d : Dominates p q) (f : p abs = q abs)
    (h : Reach q xs r) :
    Accept p xs ∧ Dominates (output p xs) r ∧ output p xs abs = r abs := by
  induction xs generalizing p q with
  | nil =>
    rw [Reach] at h
    subst r
    exact ⟨trivial,d,f⟩
  | cons z tail ih =>
    obtain ⟨b,B⟩ := z
    rw [Reach] at h
    obtain ⟨u,l,rfl,rfl,h⟩ := h
    have hu := l.dist hq
    have e := Dom_trans d (l.dominates hq)
    have g := gate_of_comparison hu e (f.trans_le (l.first hq))
    have a := pass_of_gate hp g
    obtain ⟨m,y,_⟩ := update hp a
    obtain ⟨c,j,k⟩ := ih (m.dist hp) hu (next_minimal hp a hu e rfl rfl) y h
    exact ⟨⟨a,c⟩,j,k⟩

theorem consistency (hp : Dist p) : (∃ q, Reach p xs q) ↔ Accept p xs := by
  refine ⟨?_, fun h => ⟨_,sound hp h⟩⟩
  rintro ⟨q,hq⟩
  exact (greedy hp hp (fun _ _ => le_rfl) rfl hq).1

theorem reach_dist (hp : Dist p) (h : Reach p xs q) : Dist q ∧ q id = p id := by
  induction xs generalizing p with
  | nil =>
    rw [Reach] at h
    subst q
    exact ⟨hp,rfl⟩
  | cons z tail ih =>
    obtain ⟨b,B⟩ := z
    rw [Reach] at h
    obtain ⟨_,l,_,_,w⟩ := h
    obtain ⟨x,y⟩ := ih (l.dist hp) w
    exact ⟨x,y.trans (mean_preserved hp l)⟩

theorem accept_append : Accept p (xs ++ ys) ↔ Accept p xs ∧ Accept (output p xs) ys := by
  induction xs generalizing p with
  | nil => simp [Accept, output]
  | cons z tail ih =>
    obtain ⟨b,B⟩ := z
    simp only [List.cons_append, Accept, output, ih, and_assoc]

theorem suffix (hp : Dist p) :
    (∃ q, Reach p (xs ++ ys) q) ↔ Accept p xs ∧ ∃ q, Reach (output p xs) ys q := by
  rw [consistency hp, accept_append]
  exact and_congr_right fun h => (consistency (reach_dist hp (sound hp h)).1).symm

end MomentPath
