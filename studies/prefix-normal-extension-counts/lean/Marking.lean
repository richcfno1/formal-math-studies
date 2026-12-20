import Segments

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {w v x y p : Word} {i j t m r a b k q : ℕ} {U V : Finset Word}

def Inherits (w v : Word) := ∀ x, Fits v x → Fits w x
def Barrier (w v p : Word) :=
  ¬Fits v p ∧ ∀ x a, Fits v x → Fits w (mark x p a)

theorem barrier_exists (h : Normal w) (hw : Inherits w v)
    (ht : t ≤ v.length) (hd : S v t < B w t) : ∃ p, Barrier w v p := by
  obtain ⟨z,hl,hz,_⟩ := h.greedy t
  have hf : Fits w z := by
    apply fits_check
    intro i j hi hj
    rw [hz _ (by omega),hz _ (by omega),← h.Beq hj]
    exact B_sub _ _ _
  refine ⟨zeros w.length ++ (z ++ zeros w.length),?_,?_⟩
  · intro g
    have a := g.drop w.length
    have b : Fits v (z ++ zeros w.length) := by
      simpa only [show (zeros w.length ++ (z ++ zeros w.length)).drop w.length =
        z ++ zeros w.length by simpa only [zeros_len] using
          (List.drop_left (l₁ := zeros w.length) (l₂ := z ++ zeros w.length))] using a
    have d := b 0 t ht
    rw [zero_add,S_zero,zero_add,S_left _ hl.ge,hz t le_rfl] at d
    omega
  intro x a hx
  simp only [mark,List.append_assoc]
  have f := hw x hx
  exact (f.take _).sep (hf.sep (f.drop _) le_rfl) le_rfl

theorem Barrier.locate (h : Barrier w v p) (hy : Fits v y)
    (hl : a+p.length ≤ x.length) (hr : b+p.length ≤ y.length)
    (e : mark x p a = mark y p b) : ¬a+p.length ≤ b := by
  intro l
  have c := part_mark hl
  rw [e,part_before l (by omega)] at c
  exact h.1 (c ▸ (hy.drop a).take p.length)

theorem Barrier.gain (h : Barrier w v p) (k : ℕ) :
    G v (k*p.length) * k ≤ G w (k*p.length) * 2^p.length := by
  let m := k*p.length
  let f (z : Word × ℕ) := (mark z.1 p (z.2*p.length), part z.1 (z.2*p.length) p.length)
  have inrange : ∀ x i, (x,i) ∈ good v m ×ˢ range k →
      i*p.length+p.length ≤ x.length ∧ Fits v x ∧ x.length=m ∧ i<k := by
    intro x i hi
    simp only [mem_product,mem_good,mem_range] at hi
    have a := Nat.mul_le_mul_right p.length (show i+1≤k by omega)
    rw [Nat.succ_mul] at a
    unfold m at *
    exact ⟨by omega,hi.1.2,hi.1.1,hi.2⟩
  have a : (good v m ×ˢ range k).card ≤ (good w m ×ˢ words p.length).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,i⟩ hx
      obtain ⟨l,g,b,_⟩ := inrange _ _ hx
      exact mem_product.mpr ⟨mem_good.mpr ⟨(mark_len l).trans b,h.2 _ _ g⟩,
        mem_words.mpr (part_len l)⟩
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy e
    obtain ⟨l,g,_,_⟩ := inrange _ _ hx
    obtain ⟨r,d,_,_⟩ := inrange _ _ hy
    have u : mark x p (i*p.length) = mark y p (j*p.length) := congrArg Prod.fst e
    rcases lt_trichotomy i j with b|rfl|b
    · exact False.elim (h.locate d l r u (by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right p.length (show i+1≤j from b)))
    · exact Prod.ext (mark_recover l r u (congrArg Prod.snd e)) rfl
    exact False.elim (h.locate g r l u.symm (by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right p.length (show j+1≤i from b)))
  simpa only [card_product,card_words,card_range,m,G] using a

theorem growth_gap (q n C : ℕ) :
    ∃ k, (k*q+(n+k*q)+1)*C < k*k := by
  let k := (2*q+n+1)*C+1
  refine ⟨k, lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left
    (show (2*q+n+1)*C < k by unfold k; omega) (show k>0 by unfold k; omega))⟩
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have a : 0<k := by unfold k; omega
  have b := Nat.mul_le_mul_right n a
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 2 q]
  omega

theorem Barrier.many (h : Barrier w v p) (c : ℕ) :
    ∃ m, (m+1) * (G v m * 2^c) < G w m := by
  obtain ⟨k,hk⟩ := growth_gap p.length w.length (2^w.length * 2^c * 2^p.length * 2^p.length)
  let r := k*p.length
  let m := r+(w.length+r)
  have upper : G v m ≤ G v r * (2^w.length * G v r) :=
    (G_sub _ _ _).trans (Nat.mul_le_mul_left _
      ((G_sub _ _ _).trans (Nat.mul_le_mul_right _ (G_upper _ _))))
  have g : G v r * k ≤ G w r * 2^p.length := h.gain _
  have hp := G_pos v r
  refine ⟨m,?_⟩
  apply lt_of_mul_lt_mul_right (a:=2^p.length * 2^p.length) _ (Nat.zero_le _)
  calc
    _ ≤ (m+1) * (G v r * (2^w.length * G v r) * 2^c) * (2^p.length * 2^p.length) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ upper))
    _ = (G v r * G v r) * ((m+1) * (2^w.length * 2^c * 2^p.length * 2^p.length)) := by ring
    _ < (G v r * G v r) * (k*k) :=
      Nat.mul_lt_mul_of_pos_left hk (Nat.mul_pos hp hp)
    _ = (G v r*k) * (G v r*k) := by ring
    _ ≤ (G w r*2^p.length) * (G w r*2^p.length) := Nat.mul_le_mul g g
    _ = G w r * G w r * (2^p.length * 2^p.length) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (G_lower _ _ _)

theorem Barrier.blocks (h : Barrier w v p) (c : ℕ) :
    ∃ (m t : ℕ) (U : Finset Word), G v m * 2^c < U.card ∧
      ∀ x ∈ U, x.length=m ∧ Fits w x ∧ wt x=t := by
  obtain ⟨m,hm⟩ := h.many c
  have a : Set.MapsTo wt ↑(good w m) ↑(range (m+1)) := by
    intro x hx
    rw [mem_coe,mem_range]
    have := (mem_good.mp hx).1
    have := wt_le x
    omega
  let F (t : ℕ) := (good w m).filter (fun x => wt x=t)
  by_contra! e
  have b : ∀ t, (F t).card ≤ G v m * 2^c := by
    intro t
    by_contra! d
    obtain ⟨x,hx,y⟩ := e m t (F t) d
    obtain ⟨u,i⟩ := mem_filter.mp hx
    obtain ⟨l,f⟩ := mem_good.mp u
    simp [l,f,i] at y
  have u := sum_le_card_nsmul (range (m+1)) (fun t => (F t).card) (G v m * 2^c)
    (fun t _ => b t)
  unfold G at hm
  rw [card_eq_sum_card_fiberwise a] at hm
  exact hm.not_ge (by simpa [F,G] using u)

end
end Prefix
