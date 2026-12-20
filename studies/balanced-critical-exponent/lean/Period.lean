import Sweep

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

theorem dominates_walk {g : Palette} {N K : Node} (ref : Dominates g N K)
    (w : List Bool) : Dominates g (walk N w) (walk K w) := by
  induction w generalizing N K with
  | nil => exact ref
  | cons s w ih =>
    apply ih (N:=N.step s) (K:=K.step s)
    intro u v l
    rw [up] at l ⊢
    exact ref _ _ l

def returns (g : Palette) (K J : Node) (x y : ℕ) : Bool :=
  K.L.a % g.a == (x*J.L.a) % g.a && K.R.a % g.a == (x*J.R.a) % g.a &&
  K.L.b % g.M == (y*J.L.b) % g.M && K.R.b % g.M == (y*J.R.b) % g.M

theorem scale_row {m a b A B x : ℕ} (ha : a ≡ x*A [MOD m]) (hb : b ≡ x*B [MOD m])
    {u v : ℕ} (l : m ∣ u*A + v*B) : m ∣ u*a + v*b := by
  have p := (ha.mul_left u).add (hb.mul_left v)
  rw [show u*(x*A)+v*(x*B)=x*(u*A+v*B) by ring] at p
  exact (p.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right l _)

theorem return_sound {g : Palette} {K J : Node} {x y : ℕ}
    (e : returns g K J x y) : Dominates g J K := by
  simp only [returns,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨⟨l,r⟩,a⟩,b⟩ := e
  exact fun _ _ h => ⟨scale_row (x:=x) l r h.1,scale_row (x:=y) a b h.2⟩

def pathOK (g : Palette) (I : Band) (N : Node) : List Bool → Bool
  | [] => 0 < I.l && I.r < I.b
  | s::w => scan g N ((bands w I).put s) && pathOK g I (N.step s) w

theorem endpoint {I : Band} {z : ℝ} (h : I.mem z)
    {g : Palette} {K : Node} {w : List Bool} (p : pathOK g I K w) : 0 < z ∧ z < 1 := by
  induction w generalizing K with
  | nil =>
    simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq] at p
    have l : (0 : ℝ) < I.l := by exact_mod_cast p.1
    have r : (I.r : ℝ) < I.b := by exact_mod_cast p.2
    obtain ⟨_,_,_,_,a,b⟩ := h
    constructor
    · by_contra! t
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg I.a) t]
    · by_contra! t
      nlinarith
  | cons s w ih =>
    rw [pathOK,Bool.and_eq_true] at p
    exact ih p.2

theorem pass {g : Palette} {I : Band} {K N : Node} {z : ℝ} {w : List Bool}
    (p : pathOK g I K w) (h : I.mem z) (ref : Dominates g N K)
    {k : ℕ} (rest : Covered g k (walk N w) z) :
    Covered g (w.length+k) N (transport w z) := by
  induction w generalizing K N with
  | nil => simpa only [List.length_nil,zero_add,walk,transport] using rest
  | cons s w ih =>
    rw [pathOK,Bool.and_eq_true] at p
    rw [List.length_cons,Nat.succ_add]
    have hn : Dominates g (N.step s) (K.step s) := dominates_walk ref [s]
    have zt := (scan_sound (transport_band h (s::w)) p.1 ref).1
    exact ⟨zt,s,transport w z,rfl,ih p.2 hn rest⟩

theorem Covered.shorten {g : Palette} {N : Node} {z : ℝ} {m k : ℕ}
    (h : Covered g m N z) (l : k ≤ m) : Covered g k N z := by
  induction k generalizing N z m with
  | zero => exact h.bounds
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Covered] at h
      obtain ⟨a,b,t,e,rest⟩ := h
      exact ⟨a,b,t,e,ih rest (by omega)⟩

theorem cycle {g : Palette} {I : Band} {K : Node} {z : ℝ} {w : List Bool}
    (p : pathOK g I K w) (h : I.mem z) (fixed : transport w z = z)
    (long : 0 < w.length) (back : Dominates g (walk K w) K) : Sustain g K z := by
  have loop (k : ℕ) (N : Node) (ref : Dominates g N K) : Covered g k N z := by
    induction k generalizing N with
    | zero => exact endpoint h p
    | succ k ih =>
      have follow : Dominates g (walk N w) K :=
        fun _ _ e => back _ _ (dominates_walk ref w _ _ e)
      have r := pass p h ref (ih _ follow)
      rw [fixed] at r
      exact r.shorten (by omega)
  exact fun k => loop k K (fun _ _ e => e)

def canTune (g : Palette) (q : ℕ) (I : Band) : Bool :=
  (2*g.n+3)*I.a + g.a*I.a ≤ g.a*(q*I.a + I.l) &&
    (g.a != 2 || 2*g.n*I.r ≤ (g.n+1)*I.b || (g.n+1)*I.a + 2*I.l ≤ 2*g.n*I.l)

theorem tune_sound {g : Palette} {q : ℕ} {I : Band} {z : ℝ} (sh : Shape g q)
    (h : I.mem z) (low : 0 < z) (high : z < 1)
    (p : canTune g q I) : Tuned g q z := by
  simp only [canTune,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at p
  obtain ⟨A,B,_,_,l,r⟩ := h
  refine ⟨sh,low,high,?_,?_⟩
  · have e : (2*(g.n : ℝ)+3)*I.a + g.a*I.a ≤ g.a*((q : ℝ)*I.a+I.l) := by
      exact_mod_cast p.1
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < I.a)
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg g.a)]
  intro a
  rcases p.2 with (e|e)|e
  · contradiction
  · have k : 2*(g.n : ℝ)*I.r ≤ (g.n+1:ℝ)*I.b := by exact_mod_cast e
    apply le_trans _ (le_abs_self _)
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < I.b)
    linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg g.n)]
  · have k : (g.n+1:ℝ)*I.a + 2*I.l ≤ 2*(g.n : ℝ)*I.l := by exact_mod_cast e
    apply le_trans _ (neg_le_abs _)
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < I.a)
    have n : (4:ℝ) ≤ g.n := by exact_mod_cast g.hn
    linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ (g.n : ℝ)-1 by linarith)]

def validate (g : Palette) (q : ℕ) (pre loop : List Bool) (x y : ℕ) : Bool :=
  let I := enclosure loop
  let K := walk (root q) pre
  0 < loop.length && canTune g q (bands pre I) &&
    returns g K (walk K loop) x y &&
    pathOK g I (root q) pre && pathOK g I K loop

theorem validated {g : Palette} {q : ℕ} {pre loop : List Bool} {x y : ℕ}
    (sh : Shape g q) (ok : validate g q pre loop x y) : Upper g.d := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨len,tune⟩,back⟩,p⟩,c⟩ := ok
  obtain ⟨z,h,fixed⟩ := transport_fixed loop
  have hI := periodic_band h fixed
  have tail := cycle c hI fixed len (return_sound back)
  have all : Sustain g (root q) (transport pre z) := fun k =>
    (pass p hI (fun _ _ e => e) (tail k)).shorten (by omega)
  exact construct (tune_sound sh (transport_band hI pre) (all 0).bounds.1 (all 0).bounds.2 tune) all
end Node

end
end Balance
