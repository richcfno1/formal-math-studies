import Replay

noncomputable section
namespace Phi
open scoped Classical goldenRatio
open Real
local notation "τ" => (-ψ)


variable {x y z t u v : ℝ}


variable {w : List Bool} {N : ℤ}

def startsLow (w : List Bool) := w.head? = some false

theorem starts_low_iff (hne : w≠[]) (hs : Starts x w) : x<τ ↔ startsLow w := by
  cases w with
  | nil => contradiction
  | cons b w => rw [← low_bit,hs.1];simp [startsLow]

theorem place_twin (w : List Bool) (h : Twin x y) : Twin (place w x) (mate w y) :=
  (value_twin w).add ((Twin.tau.pow _).mul h)

theorem unplace (h : Twin (place w t) y) : ∃ u, Twin t u ∧ y=mate w u := by
  have hh := (Twin.phi.pow (width w)).mul (h.sub (value_twin w))
  unfold place at hh
  rw [add_sub_cancel_left,← mul_assoc,← mul_pow,phi_tau,one_pow,one_mul] at hh
  exact ⟨_,hh,h.unique (place_twin w hh)⟩

def idx (k n : ℕ) : ℤ := if Even k then -((n:ℤ)+1) else (n:ℤ)+1

theorem sign_bound (h : Legal w) (ha : 1≤u) :
    0<S w+φ^width w*u ∧ S w-φ^width w*u<0 := by
  have hb := mate_bound h
  have hc := mul_le_mul_of_nonneg_left ha (pow_nonneg goldenRatio_pos.le (width w))
  exact ⟨by linarith [neg_le_abs (S w)],by linarith [le_abs_self (S w)]⟩

theorem interior (h : Legal w) (n : ℕ) :
    0<mate w (atPsi (idx (width w) n)) := by
  unfold mate idx
  split
  next he =>
    rw [he.neg_pow]
    exact (sign_bound h (by linarith [frac_neg (show -((n:ℤ)+1)<0 by omega),
      goldenRatio_sq,goldenRatio_pos])).1
  next ho =>
    rw [(Nat.not_even_iff_odd.mp ho).neg_pow,neg_mul,← mul_neg]
    exact (sign_bound h (by linarith [frac_pos (show 0<(n:ℤ)+1 by omega),
      one_lt_goldenRatio])).1

theorem indices (h : Legal w) {a : ℤ} (hy : 0<mate w (atPsi a)) :
    (a=0 ∧ 0<S w) ∨ ∃ n, a=idx (width w) n := by
  by_cases ha : a=0
  · exact Or.inl ⟨ha,by simpa [ha,mate,atPsi] using hy⟩
  right
  unfold mate at hy
  rcases lt_or_gt_of_ne ha with ha|ha
  · have hh := sign_bound (u:=atPsi a) h (by linarith [frac_neg ha,goldenRatio_sq,goldenRatio_pos])
    rcases Nat.even_or_odd (width w) with he|ho
    · exact ⟨(-a-1).toNat,by rw [idx,ite_eq_left he];omega⟩
    rw [ho.neg_pow] at hy
    linarith
  have hh := sign_bound (u:= -atPsi a) h (by linarith [frac_pos ha,one_lt_goldenRatio])
  rcases Nat.even_or_odd (width w) with he|ho
  · rw [he.neg_pow] at hy
    linarith
  exact ⟨(a-1).toNat,by rw [idx,ite_eq_right (Nat.not_even_iff_odd.mpr ho)];omega⟩

def base (w : List Bool) := tr (L w) (S w)
def pin (w : List Bool) (a : ℤ) := tr (place w (atPhi a)) (mate w (atPsi a))
def core (w : List Bool) (n : ℕ) := pin w (idx (width w) n)

/-- Padded occurrences on Dekking's domain with nonempty negative part. -/
def Occ (w : List Bool) : Set ℤ :=
  {N | 2≤N ∧ ∃ x, Expansion N x ∧ Starts x w}

theorem location (h : Legal w) (hne : w≠[]) :
    N∈Occ w ↔ (0<S w ∧ Around (startsLow w) (base w) N) ∨
      ∃ n, Around (startsLow w) (core w n) N := by
  constructor
  · rintro ⟨hn,x,hE,hs⟩
    obtain ⟨hx,hu,y,ht,_,_,_⟩ := hE.info
    obtain ⟨hy,ha⟩ := (trace_criterion ht hx hu).mp ⟨hn,hE⟩
    rw [starts_low_iff hne hs] at ha
    obtain ⟨t,h1,h2,rfl⟩ := (cylinder h).mp ⟨hx,hu,hs⟩
    obtain ⟨u,hu,rfl⟩ := unplace ht
    obtain ⟨a,rfl,rfl⟩ := hu.frac h1 h2
    rcases indices h hy with ⟨rfl,hp⟩ | ⟨n,rfl⟩
    · exact Or.inl ⟨hp,by simpa [place,mate,atPhi,atPsi,base] using ha⟩
    exact Or.inr ⟨n,ha⟩
  have hk {x y : ℝ} (ht : Twin x y) (hy : 0<y)
      (hs : 0≤x ∧ x<1 ∧ Starts x w) (ha : Around (startsLow w) (tr x y) N) : N∈Occ w := by
    rw [← starts_low_iff hne hs.2.2] at ha
    obtain ⟨hn,hE⟩ := (trace_criterion ht hs.1 hs.2.1).mpr ⟨hy,ha⟩
    exact ⟨hn,x,hE,hs.2.2⟩
  rintro (⟨hy,ha⟩|⟨n,ha⟩)
  · exact hk (value_twin w) hy (word_replay h) ha
  obtain ⟨hl,hu⟩ := frac_bounds (idx (width w) n)
  exact hk (place_twin w (frac_twin _)) (interior h n) ((cylinder h).mpr
    ⟨_,hl,hu,rfl⟩) ha

end Phi
