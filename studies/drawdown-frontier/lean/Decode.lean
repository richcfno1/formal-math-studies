import Reduction

/-! Inverse transformation for arbitrary plan payoffs. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

def inverse (h : ℝ → ℝ) : ℝ → ℝ → Payoff → Payoff
  | _, _, g, [] => g []
  | m, x, g, w :: u =>
    let c := g (List.replicate (u.length+1) m)
    (inverse h w w (fun q => g (w :: q)) u - (1 - win h m x w) * c) / win h m x w

def decode (h : ℝ → ℝ) (m x : ℝ) (K : Law) : Law :=
  fun g => K (inverse h m x g)

theorem win_positive (hm : h m < x) (hx : x ≤ m) {z} (hz : m ≤ z) :
    0 < win h m x z :=
  div_pos (sub_pos.mpr hm) (sub_pos.mpr (hm.trans_le (hx.trans hz)))

theorem inverse_flat (hm : h m < x) (hx : x ≤ m) (n : ℕ) (g : Payoff) :
    inverse h m x g (List.replicate n m) = g (List.replicate n m) := by
  induction n generalizing x g with
  | zero => rfl
  | succ n ih =>
    have d := win_positive hm hx le_rfl
    rw [List.replicate_succ, inverse, ih (hm.trans_le hx) le_rfl]
    simp only [List.length_replicate, List.replicate_succ]
    field_simp
    ring

theorem evaluate (h : ℝ → ℝ) (m x : ℝ) (p : List ℝ) (F G : Payoff) (a b : ℝ)
    (e : ∀ u, u.length = p.length → a * F u + b = G u) :
    a * ladder h m x p F + b = ladder h m x p G := by
  induction p generalizing m x F G with
  | nil => exact e [] rfl
  | cons z p ih =>
    have u := ih z z (fun q => F (z :: q)) (fun q => G (z :: q))
      (fun q hq => e _ (by simp [hq]))
    have v := e (List.replicate (p.length+1) m) (by simp)
    simp only [ladder, push, freeze]
    linear_combination win h m x z * u + (1 - win h m x z) * v

theorem inverse_ladder (f : Floor h B) (s : State h B m x)
    (hx : h m < x) {p} (v : Plan B m p) (g : Payoff) :
    decode h m x (ladder h m x p) g = g p := by
  induction p generalizing m x g with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨lo, hi, vp⟩ := v
    have hz := f z (s.1.trans_le lo) hi
    have d := win_positive hx s.2.2.2 lo
    have j := ih (m := z) (x := z) ⟨s.1.trans_le lo, hi, hz.le, le_rfl⟩ hz vp
      (fun u => g (z :: u))
    unfold decode at j ⊢
    simp only [ladder, freeze, push, inverse_flat hx s.2.2.2]
    refine Eq.trans (evaluate h z z p _ _ _ _ ?_) j
    intro u hu
    simp only [inverse, hu]
    field_simp
    ring

end RecordLaw
