import Recovery

namespace DiskMetric

/-- Compare the observed residue at d with the prediction from all
previously detected digits. A new digit contributes exactly two. -/
def scan (sample : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | d+1 =>
    let prev := scan sample d
    if sample d % 3 = mass prev d % 3 then prev else d :: prev

def samples (l : List ℕ) (d : ℕ) := ties l (cap l - d) % 3

def prices : List ℕ → List ℕ
  | [] => []
  | a::l => (a-l.sum) :: prices l

def decode (C B : ℕ) (sample : ℕ → ℕ) :=
  prices (restore C (scan sample B).reverse)

variable {l : List ℕ} {a B : ℕ}

theorem jump (ha : 0 < a) (hl : Positive l) : mass (a::l) a = mass l a + 2 := by
  rw [mass_step]
  unfold layer
  simp only [sub_self,initial hl,negative l (d := (a:ℤ)-2*a) (by omega),
    negative l (d := 0-a) (by omega),negative l (d := 0-2*a) (by omega),
    negative l (d := (a:ℤ)-2*a-a) (by omega),negative l (d := (a:ℤ)-2*a-2*a) (by omega)]

theorem increment (hl : Positive l) (d : ℕ) :
    visible (d+1) (digits l) = visible d (digits l) ∨
    (0 < d ∧ visible (d+1) (digits l) = d :: visible d (digits l)) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons w l ih =>
    obtain ⟨hw,ht⟩ := weights hl
    have hsmall (b : ℕ) (hb : digit w l ≤ b) : visible b (digits l) = digits l := by
      apply List.filter_eq_self.mpr
      intro x hx
      have := capacity_bound l x hx
      unfold digit at hb
      exact decide_eq_true (by omega)
    rw [digits]
    rcases lt_trichotomy (digit w l) d with h | he | h
    · left
      have ha := hsmall d h.le
      have hb := hsmall (d+1) (by omega)
      unfold visible at *
      simp [h,show digit w l < d+1 by omega,ha,hb]
    · right
      refine ⟨by unfold digit at he; omega,?_⟩
      have ha := hsmall d he.le
      have hb := hsmall (d+1) (by omega)
      unfold visible at *
      simp [he,ha,hb]
    · have ih' := ih ht
      unfold visible at *
      simpa [show ¬digit w l < d+1 by omega,show ¬digit w l < d by omega] using ih'

theorem scan_exact (hl : Positive l) (hb : B ≤ cap l) :
    scan (samples l) B = visible B (digits l) := by
  induction B with
  | zero => simp [scan,visible]
  | succ d ih =>
    have hs : samples l d = mass (visible (d+1) (digits l)) d % 3 := by
      rw [samples,spectrum,show (cap l:ℤ) - ((cap l-d:ℕ):ℤ) = d by omega,
        cutoff _ (B := d+1) (by omega)]
    rw [scan,ih (by omega),hs]
    dsimp only
    rcases increment hl d with h | ⟨hd,h⟩
    · rw [h]
      simp
    · have hp : Positive (visible d (digits l)) := by
        intro x hx
        exact (ordered hl).2 x (List.mem_reverse.mpr (List.mem_filter.mp hx).1)
      rw [h,jump hd hp]
      split
      · omega
      · rfl

theorem prices_digits (l : List ℕ) : prices (digits l) = l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [digits,prices,ih,capacity_sum,digit,Nat.add_sub_cancel]

theorem decoder_exact (hl : Positive l) (hb : B ≤ cap l) (hh : cap l ≤ 2*B) :
    decode (cap l) B (samples l) = l := by
  have he : (visible B (digits l).reverse) = (visible B (digits l)).reverse :=
    List.filter_reverse
  have hm := restore_exact hl hh
  rw [he] at hm
  unfold decode
  rw [scan_exact hl hb]
  have hr : restore (cap l) (visible B (digits l)).reverse = digits l := hm
  exact (congrArg prices hr).trans (prices_digits l)

end DiskMetric
