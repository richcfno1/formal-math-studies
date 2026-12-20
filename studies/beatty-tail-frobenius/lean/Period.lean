import Translate

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


variable {m s : ℕ}

theorem lift (h : Shift a m s) (hg : Small a n p x) (hx : 0<x) :
    Can a (n+s) (x+p*(m:ℤ)) := by
  obtain ⟨l,hl,rfl,hj⟩ := hg
  have hu := shift_up h hl
  have h0 : (0:ℤ)≤l.length*(m:ℤ) := by positivity
  have he : ((p-l.length:ℕ):ℤ)=(p:ℤ)-l.length := by omega
  have hh := add_multiple h hu (by omega) (p-l.length)
  rw [he] at hh
  convert hh using 1
  ring

theorem lower (ha : 1≤a) (h : Shift a m s) (hg : Small a (n+s) p (x+p*(m:ℤ)))
    (hx : ((p:ℤ)-1)*(coin a n+p*(m:ℤ))<x) : Can a n x := by
  obtain ⟨l,hl,hs,hj⟩ := hg
  have hd := shift_down h hl
  rw [hs] at hd
  rcases hj.eq_or_lt with rfl|hj
  · rw [add_sub_cancel_right] at hd
    obtain ⟨L,hL,he,_⟩ := hd
    exact ⟨L,hL,he⟩
  have h0 : ((p-l.length:ℕ):ℤ)=(p:ℤ)-l.length := by omega
  have h1 : (l.length:ℤ)≤p-1 := by omega
  have h2 : coin a n+(p-l.length:ℕ)*(m:ℤ)≤coin a n+p*(m:ℤ) :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by omega) (by positivity)) _
  have h3 : 0≤coin a n+(p-l.length:ℕ)*(m:ℤ) :=
    add_nonneg (le_trans (by omega : 0≤(n:ℤ)) (coin_ge ha n)) (by positivity)
  have h4 := mul_le_mul h1 h2 h3 (by omega)
  have h5 : (l.length:ℤ)*m≤(p:ℤ)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hh := sub_multiple ha h (p-l.length) hd (by linarith)
  rw [h0] at hh
  convert hh using 1
  ring

theorem affine_period (ha : 1≤a) (hp : 0<p) (hu : Upper a p) (hl : Lower a p)
    (h : Shift a m s) :
    ∃ N : ℕ, ∀ n≥N, G a (n+s)=G a n+p*(m:ℤ) := by
  obtain ⟨C,hC,hb⟩ := bounds ha hp hu hl
  obtain ⟨N,hN⟩ := compression ha hp hu
  refine ⟨max N (C+(p:ℤ)*p*m+1).toNat,fun n hn => ?_⟩
  have h1 := (abs_le.mp (hb n).2).1
  have h2 : C+(p:ℤ)*p*m+1≤coin a n := by have := coin_ge ha n;omega
  have h3 : ((p:ℤ)-1)*(coin a n+p*(m:ℤ)) < G a n := by
    have h0 : (0:ℤ)≤(p:ℤ)*m := by positivity
    linarith
  have h4 : 0<G a n := lt_of_le_of_lt
    (mul_nonneg (by omega) (add_nonneg (by have := coin_ge ha n;omega) (by positivity))) h3
  apply le_antisymm
  · by_contra! hd
    let x := G a (n+s)-p*(m:ℤ)
    have hx : G a n<x := by unfold x;linarith
    have hg : Can a n x := by
      by_contra hg
      exact hx.not_ge ((hb n).1.2 (show x∈Gap a n from hg))
    have hh := lift h ((hN n (by omega) x).mp hg) (h4.trans hx)
    rw [show x+p*(m:ℤ)=G a (n+s) by unfold x;ring] at hh
    exact (hb _).1.1 hh
  apply (hb _).1.2
  intro hc
  exact (hb n).1.1 (lower ha h ((hN _ (by omega) _).mp hc) h3)

end Beatty
