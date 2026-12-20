import Criterion
import Marking
import Tiles

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {w v x y p : Word} {i j t m r a b k q : ℕ} {U V : Finset Word}

theorem lower_growth (h : Normal w) (s : Starts w) (ne : 0<U.card)
    (hu : ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t) :
    ∃ l, ∀ k, U.card^k ≤ ext w (l+k*(m+guard w)) := by
  let L := m+guard w
  let A := (3*t+1)*L
  have le : w.length ≤ A := by
    have c := Nat.mul_le_mul_right L (show 1 ≤ 3*t+1 by omega)
    rw [one_mul] at c
    unfold A
    exact le_trans (by unfold L guard; omega : w.length ≤ L) c
  let l := A-w.length
  have ln : w.length+l=A := by unfold l; omega
  obtain ⟨z,hl,hn,hq⟩ := h.suffix l
  have zl : (w++z).length=A := by simp [hl,ln]
  have d : ∀ i, i≤(w++z).length → S (w++z) i=B w i := by
    intro i hi
    by_cases g : i≤w.length
    · rw [S_left _ g,h.Beq g]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge g)
    rw [S_after,h.BQ,hq j (by omega)]
  refine ⟨l,?_⟩
  intro k
  rw [← row_card w false hu]
  apply card_le_card_of_injOn (fun y => z++y)
  · intro y hy
    have b := row_normal s hu ne hy zl hn.fits d
    rw [List.append_assoc] at b
    exact mem_exts.mpr ⟨by rw [List.length_append,hl,(row_size w false hu hy).1],b⟩
  intro y hy x hx e
  exact List.append_inj_right e rfl

theorem upper_growth (v : Word) (l k m c : ℕ) :
    ext v (l+k*(m+c)) ≤ 2^l * (G v m *2^c)^k := by
  have a : ext v (l+k*(m+c)) ≤ G v (l+k*(m+c)) := by
    apply card_le_card
    intro y hy
    obtain ⟨b,h⟩ := mem_exts.mp hy
    exact mem_good.mpr ⟨b,h.tail⟩
  refine a.trans ((G_sub _ _ _).trans (Nat.mul_le_mul (G_upper _ _)
    ((G_pow _ _ _).trans ?_)))
  exact Nat.pow_le_pow_left ((G_sub _ _ _).trans (Nat.mul_le_mul_left _ (G_upper _ _))) _

theorem Barrier.separate (f : Barrier w v p) (h : Normal w) (s : Starts w) :
    ¬ Same w v := by
  intro g
  obtain ⟨m,t,U,d,hu⟩ := f.blocks (guard w+1)
  have ne : 0<U.card := by omega
  obtain ⟨l,hl⟩ := lower_growth h s ne hu
  have a := hl (l+1)
  have b : 0<m+guard w := by unfold guard; omega
  have c := Nat.mul_pos (show 0<l+1 by omega) b
  rw [g _ (by omega)] at a
  have e := a.trans (upper_growth _ _ _ _ _)
  rw [pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2] at d
  have u := Nat.pow_le_pow_left d.le (l+1)
  rw [mul_pow] at u
  have site : 0<G v m *2^guard w := Nat.mul_pos (G_pos _ _) (Nat.pow_pos (by decide))
  have l1 := Nat.le_of_mul_le_mul_right (u.trans e) (Nat.pow_pos site)
  rw [pow_succ] at l1
  have z : 0<2^l := Nat.pow_pos (by decide)
  omega

theorem Same.rigid (g : Same w v) (h : Normal w) (k : Normal v)
    (s : Starts w) (u : Starts v) (l : w.length≤v.length) (ht : t≤v.length) :
    S v t=B w t := by
  have i : Inherits w v := by
    intro x hx
    exact hx.weaken l (fun j hj => (g.prefix h k s u hj (by omega)).ge)
  have a := (i _ (normal_iff.mp k)).bound t
  refine le_antisymm a (le_of_not_gt ?_)
  intro b
  obtain ⟨p,d⟩ := barrier_exists h i ht b
  exact d.separate h s g

theorem Same.globalQ (g : Same w v) (h : Normal w) (k : Normal v)
    (s : Starts w) (u : Starts v) (l : w.length≤v.length) (m : ℕ) :
    Q w m = Q v m := by
  have a : ∀ i, i ≤ v.length → S v i=B w i := fun _ e => g.rigid h k s u l e
  have p : ∀ i, i ≤ w.length → S w i=S v i :=
    fun _ hi => g.prefix h k s u hi (by omega)
  have cap : ∀ i, min (wt w) (S w i)=min (wt w) (S v i) := by
    intro i
    by_cases e : i≤w.length
    · rw [p _ e]
    have b := p _ le_rfl
    rw [S_end] at b
    rw [S_sat (show w.length≤i by omega)]
    have := S_mono v (show w.length≤i by omega)
    omega
  have z : wt w ≤ wt v := by
    have b := p _ le_rfl
    rw [S_end] at b
    exact b.trans_le (S_le _ _)
  have first : ∀ i, i≤w.length → Q w i=Q v i := by
    intro i hi
    have d := h.Qsub 0 i
    rw [zero_add,h.Qzero,zero_add,h.Beq hi] at d
    exact g.initial h k le_rfl z cap (.inl (d.trans (S_le _ _)))
  have f : ∀ x, Fits w x ↔ Fits v x := by
    intro x
    constructor
    · intro hx i t ht
      rw [a t ht]
      exact hx.all _ _
    intro hx
    exact hx.weaken l (fun i hi => (p _ hi).ge)
  have transport : ∀ y z : Word, Normal y → Normal z → w.length ≤ z.length →
      (∀ i, i≤z.length → S z i=B w i) →
      (∀ i, i≤w.length → Q y i=Q z i) →
      (∀ x, Fits w x ↔ Fits z x) → (∀ x, Fits w x ↔ Fits y x) →
      Q y m ≤ Q z m := by
    intro y z hy hz hzlen hzB e fz fy
    obtain ⟨x,hx,hp,hq⟩ := hy.suffix m
    have hf := (fy x).mpr hp.tail
    have fit : Fits w (z++x) := by
      apply fits_check
      intro i t hi ht
      by_cases b : z.length≤i
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
        rw [Nat.add_assoc,S_after,S_after]
        have := hf r t ht
        omega
      by_cases c : i+t≤z.length
      · rw [S_left _ c,S_left _ (by omega),hzB _ c,hzB _ (by omega),← h.Beq ht]
        exact B_sub _ _ _
      let j := i+t-z.length
      have lj : z.length+j=i+t := by unfold j; omega
      have le : j≤w.length := by omega
      have jm : j≤m := by simp only [List.length_append] at hi; omega
      have b1 : S (z++x) (i+t) ≤ B w (i+t) := by
        rw [← lj,S_after,hq j jm,e j le,← hz.BQ]
        apply B_le
        intro r lr hr
        exact ((fz r).mpr hr).le lr
      rw [S_left _ (show i≤z.length by omega),hzB _ (by omega),← h.Beq ht]
      exact b1.trans (B_sub w i t)
    have b := ((fz _).mp fit).bound (z.length+m)
    rw [S_after,hq _ le_rfl,hz.BQ] at b
    omega
  exact le_antisymm (transport w v h k l a first f (fun _ => Iff.rfl))
    (transport v w k h le_rfl (fun _ e => (h.Beq e).symm)
      (fun _ hi => (first _ hi).symm) (fun _ => Iff.rfl) f)

end
end Prefix
