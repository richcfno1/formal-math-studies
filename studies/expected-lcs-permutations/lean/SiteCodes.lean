import ArbitraryPrime

namespace Permutations
namespace Prime

variable {p : ℕ} [Fact (Nat.Prime p)] {B : Type}
variable {r : B → ZMod p → ℕ} {c : B → B → ℕ}

def pairCode (bd : ∀ b x, r b x < p) (z w : Input p B) (x : Poly p) :
    Fin (2*p) × Fin 2 :=
  (⟨r z.2.1 (value z.1 x) + r w.2.1 (value w.1 x), by
    have h := bd z.2.1 (value z.1 x)
    have g := bd w.2.1 (value w.1 x)
    omega⟩, ⟨((slope z.1 x).val + (slope w.1 x).val)/p, by
    have h := ZMod.val_lt (slope z.1 x)
    have g := ZMod.val_lt (slope w.1 x)
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega⟩)

theorem two_codes (hp : 2 < p) (inj : ∀ b, Function.Injective (r b))
    (bd : ∀ b x, r b x < p) (z w : Input p B) (d : z.1 ≠ w.1) :
    Coded (score r z) (score r w) (4*p) := by
  apply code_from (pairCode bd z w) (by simp; omega)
  intro x y hz hw eq
  have hm := congrArg (fun a => a.1.val) eq
  have hc := congrArg (fun a => a.2.val) eq
  simp only [pairCode] at hm hc
  have hs := top bd hz
  have ht := top bd hw
  have es : value z.1 x = value z.1 y := inj z.2.1 (by omega)
  have et : value w.1 x = value w.1 y := inj w.2.1 (by omega)
  exact two_sites hp d es et (middle bd hz es) (middle bd hw et) hc

theorem one_code (bd : ∀ b x, r b x < p) (hc : ∀ b d, Coded (r b) (r d) (c b d))
    (t : ZMod p) (u v a b : B) :
    Coded (score r (t,u,v)) (score r (t,a,b)) (c u a * (p * c v b)) := by
  obtain ⟨f,hf⟩ := hc u a
  obtain ⟨g,hg⟩ := hc v b
  apply code_from (fun x => (f (value t x),slope t x,g x.1)) (by simp [ZMod.card])
  intro x y hz hw eq
  have hm := congrArg (fun a => a.1) eq
  have hd := congrArg (fun a => a.2.1) eq
  have ha := congrArg (fun a => a.2.2) eq
  have es : value t x = value t y := hf _ _
    (top (z := (t,u,v)) bd hz) (top (z := (t,a,b)) bd hw) hm
  have ea : x.1 = y.1 := hg _ _
    (bottom (z := (t,u,v)) hz es hd) (bottom (z := (t,a,b)) hw es hd) ha
  exact reconstruct es hd ea

def surcharge (c : B → B → ℕ) (z w : Input p B) : ℕ :=
  if z.1 = w.1 then c z.2.1 w.2.1 * (p * c z.2.2 w.2.2) else 0

theorem coded_up {A : Type} {g h : A → ℕ} {m n : ℕ} (c : Coded g h m) (le : m ≤ n) :
    Coded g h n := by
  obtain ⟨f,hf⟩ := c
  exact code_from f (by simpa using le) hf

theorem uniform_code (hp : 2 < p) (inj : ∀ b, Function.Injective (r b))
    (bd : ∀ b x, r b x < p) (hc : ∀ b d, Coded (r b) (r d) (c b d)) (z w : Input p B) :
    Coded (score r z) (score r w) (4*p + surcharge c z w) := by
  by_cases d : z.1 = w.1
  · obtain ⟨t,u,v⟩ := z
    obtain ⟨s,a,b⟩ := w
    change t = s at d
    subst s
    exact coded_up (one_code bd hc t u v a b) (by simp [surcharge])
  exact coded_up (two_codes hp inj bd z w d) (Nat.le_add_right _ _)

end Prime
end Permutations
