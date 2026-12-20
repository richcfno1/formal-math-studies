import Basis

namespace Shevelev
noncomputable section
variable {R : Type*} [CommRing R]

def Aff (m : R) (f : R → R) : Prop :=
  ∃ b : R, ∀ t, f t = f 0 + t*m*b

theorem Aff.plus {m : R} {f g : R → R} (h : Aff m f) (l : Aff m g) :
    Aff m (fun t => f t + g t) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := l
  refine ⟨u+v,fun t => ?_⟩
  dsimp only
  rw [hu t,hv t]
  ring

theorem Aff.times {m : R} {f g : R → R} (h : Aff m f) (l : Aff m g)
    (hm : m*m=0) : Aff m (fun t => f t * g t) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := l
  refine ⟨u*g 0+v*f 0,fun t => ?_⟩
  dsimp only
  rw [hu t,hv t]
  linear_combination t^2*u*v * hm

theorem affine (x m : R) (hm : m*m=0) (n : ℕ) :
    Aff m (fun t => B (x+t*m) n) ∧ Aff m (fun t => D (x-t*m) n) ∧
      Aff m (fun t => S (x-t*m) (x+t*m) n) := by
  induction n with
  | zero => simp [Aff,B,D,S]; exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  | succ n ih =>
    simp only [B,S,D]
    have h : Aff m (fun t => x+t*m+n) := ⟨1,fun t => by ring⟩
    have l : Aff m (fun t => x-t*m-n-1) := ⟨-1,fun t => by ring⟩
    exact ⟨ih.1.times h hm,ih.2.1.times l hm,ih.2.1.plus (ih.2.2.times h hm)⟩

structure Step (x : R) (n : ℕ) (w g : R) : Prop where
  ww : w*w=0
  wg : w*g=0
  db : ∀ k : ℕ, D (x-↑(k*n)) n = B x n - (k+1:R)*w
  bb : ∀ k : ℕ, B (x+↑(k*n)) n = B x n + (k:R)*w
  ss : ∀ k : ℕ, S (x-↑(k*n)) (x+↑(k*n)) n = S x x n + (k:R)*g

theorem steps (x : R) (n : ℕ) (h : (n:R)*n=0) :
    ∃ w g : R, Step x n w g ∧ (n:R) ∣ w ∧ (n:R) ∣ g := by
  obtain ⟨⟨b,hb⟩,_,⟨u,hu⟩⟩ := affine x n h n
  simp only [zero_mul,add_zero,sub_zero] at hb hu
  refine ⟨n*b,n*u,⟨?_,?_,?_,?_,?_⟩,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · linear_combination b^2*h
  · linear_combination b*u*h
  · intro k
    rw [← B_rev,Nat.cast_mul,show x-k*n-n=x+(-(k+1:R))*n by ring,hb]
    ring
  · intro k
    rw [Nat.cast_mul,hb]
    ring
  · intro k
    rw [Nat.cast_mul,hu]
    ring

end
end Shevelev
