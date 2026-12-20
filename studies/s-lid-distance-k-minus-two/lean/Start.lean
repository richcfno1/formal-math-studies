import Candidate

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem start (p : Source S a) : a 1 = 1 := by
  have t := pos p (by decide : 1≤1)
  by_contra! f
  obtain ⟨L,h,e⟩ := smaller p (by decide : 1≤1) (by omega : 1<a 1)
  rw [empty_sum h] at e
  omega

theorem index_le (p : Source S a) (h : 1≤n) : n ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      exact pos p h
    have := ih (by omega)
    have := grows p (by omega : 1≤n) (show n<n+1 by omega)
    omega

theorem initial (p : Source (band k 2) a) (h : 1≤n) (t : n<k) : a n=n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : n=0
    · subst n
      exact start p
    have z := index_le p h
    have q := ih (by omega) (by omega)
    by_contra! u
    obtain ⟨L,w,e⟩ := smaller p h (by omega : n+1<a (n+1))
    have := short p w (by omega)
    change (∑ j ∈ L,a j) ≤ a n at this
    omega

theorem pair (a : ℕ → ℕ) (hk : 3≤k) (b : 1≤i) (t : j-i=k-2) :
    Rep (band k 2) a j (a j+a i) := by
  refine ⟨insert j {i},add_last (L:={i}) (m:=i) (by simp [Legal,b]) (by omega) ?_,?_⟩
  · intro r u
    rw [mem_singleton] at u
    rw [u,band_mem]
    omega
  rw [sum_insert (by simp;omega),sum_singleton]

theorem only_pair (a : ℕ → ℕ) (h : Legal (band k 2) m L) (b : m≤k+1) (u : m∈L) :
    (∑ i ∈ L,a i)=a m ∨ (∑ i ∈ L,a i)=a m+a (m-(k-2)) := by
  rw [← sum_erase_add _ _ u,add_comm]
  rcases (L.erase m).eq_empty_or_nonempty with e|v
  · left
    rw [e,sum_empty,add_zero]
  right
  have f (i : ℕ) (hi : i∈L.erase m) : i=m-(k-2) := by
    obtain ⟨ne,g⟩ := mem_erase.mp hi
    have := h.1 _ g
    have := gap h g u (by omega)
    omega
  obtain ⟨i,hi⟩ := v
  have e : L.erase m={m-(k-2)} := by
    ext j
    rw [mem_singleton]
    exact ⟨f j,fun hj => (show i=j by rw [f i hi,hj]) ▸ hi⟩
  rw [e,sum_singleton]

theorem jump0 (p : Source (band k 2) a) (hk : 7≤k) : a k=k+1 := by
  have b := initial p (by omega : 1≤k-1) (by omega)
  have w := index_le p (by omega : 1≤k)
  have t : a k≠k := by
    intro u
    have g := pair a (by omega : 3≤k) (by decide : 1≤1) (by omega : k-1-1=k-2)
    rw [b,start p,show k-1+1=a k by omega] at g
    exact missing p (by omega) g
  by_contra! z
  obtain ⟨L,h,e⟩ := smaller p (by omega : 1≤k) (by omega : k+1<a k)
  obtain ⟨T,f,d⟩ := peel p h
  have := short p f (by omega)
  rw [show k-1-(k-2)=1 by omega,start p] at this
  omega

theorem up_to_k (p : Source (band k 2) a) (hk : 7≤k) (h : Legal (band k 2) k L) :
    (∑ i ∈ L,a i)≤k+3 := by
  obtain ⟨T,f,d⟩ := peel p h
  have := short p f (by omega)
  rw [show k-(k-2)=2 by omega,initial p (by decide : 1≤2) (by omega)] at this
  rw [jump0 p hk] at d
  omega

theorem jump1 (p : Source (band k 2) a) (hk : 7≤k) : a (k+1)=k+2 := by
  have b := jump0 p hk
  have q := grows p (by omega : 1≤k) (by omega : k<k+1)
  by_contra! t
  obtain ⟨L,h,e⟩ := smaller p (by omega : 1≤k+1) (by omega : k+2<a (k+1))
  change Legal (band k 2) k L at h
  by_cases u : k∈L
  · have := only_pair a h (by omega) u
    rw [show k-(k-2)=2 by omega,initial p (by decide : 1≤2) (by omega)] at this
    omega
  obtain ⟨T,f,d⟩ := peel p (down h u)
  have := short p f (by omega)
  rw [show k-1-(k-2)=1 by omega,start p] at this
  rw [initial p (by omega : 1≤k-1) (by omega)] at d
  omega

theorem jump2 (p : Source (band k 2) a) (hk : 7≤k) : a (k+2)=k+4 := by
  have b := jump1 p hk
  have q := grows p (by omega : 1≤k+1) (by omega : k+1<k+2)
  have t : a (k+2)≠k+3 := by
    intro u
    have g := pair a (by omega : 3≤k) (by decide : 1≤2) (by omega : k-2=k-2)
    rw [jump0 p hk,initial p (by decide : 1≤2) (by omega),show k+1+2=a (k+2) by omega] at g
    exact missing p (by omega : 1≤k+2) (raise g (by omega))
  by_contra! z
  obtain ⟨L,h,e⟩ := smaller p (by omega : 1≤k+2) (by omega : k+4<a (k+2))
  change Legal (band k 2) (k+1) L at h
  by_cases u : k+1∈L
  · have := only_pair a h (by omega) u
    rw [show k+1-(k-2)=3 by omega,initial p (by decide : 1≤3) (by omega)] at this
    omega
  have := up_to_k p hk (down h u)
  omega

theorem begins (p : Source (band k 2) a) (hk : 7≤k) (b : 1≤n) (z : n≤k+2) :
    a n=term k n := by
  by_cases t : n<k
  · rw [low t,initial p b t]
  have : n=k ∨ n=k+1 ∨ n=k+2 := by omega
  rcases this with rfl|rfl|rfl
  · rw [jump0 p hk,k0 (by omega)]
  · rw [jump1 p hk,k1]
  rw [jump2 p hk,k2]

end
end Lid
