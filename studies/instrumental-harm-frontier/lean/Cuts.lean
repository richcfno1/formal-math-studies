import Model

/-! Every threshold cut sees a sum of two positive parts. Four maxima
per switcher type suffice, regardless of the outcome alphabet size. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


abbrev Mask := Bool × Bool

def pick (b : Bool) (z : ℝ) := if b then z else 0

def shift (a : Mask) (x y : ℝ) := pick a.1 x + pick a.2 y

theorem pick_add (b : Bool) (x y : ℝ) : pick b (x+y) = pick b x + pick b y := by
  cases b <;> simp [pick]

theorem pick_le (b : Bool) (x : ℝ) : pick b x ≤ max 0 x := by
  cases b <;> simp [pick]

theorem pick_eq (x : ℝ) : ∃ b, pick b x = max 0 x := by
  rcases le_total 0 x with h|h
  · exact ⟨true,(max_eq_right h).symm⟩
  · exact ⟨false,(max_eq_left h).symm⟩

def Data.X (o : Data n) (d : Rule n) := pre o.u (edge n d)
def Data.Y (o : Data n) (d : Rule n) := post o.v (d 0)
def Data.E (o : Data n) (d : Rule n) := post o.u (edge n d)
def Data.G (o : Data n) (d : Rule n) := pre o.v (d 0)

def leftOffset (o : Data n) (d : Rule n) (k : Level n) := pre o.u (min k.val (edge n d)) - o.X d
def rightOffset (o : Data n) (d : Rule n) (k : Level n) := post o.v (d k) - o.Y d

def line (o : Data n) (d : Rule n) (p q : Marg n) (a : Mask) (k : Level n) : ℝ :=
  -pre p (min k.val (edge n d)) - post q (d k) + shift a (leftOffset o d k) (rightOffset o d k)

def intercept (o : Data n) (d : Rule n) (p q : Marg n) (a : Mask) := peak (line o d p q a)

def envelope (o : Data n) (d : Rule n) (p q : Marg n) (x y : ℝ) : ℝ :=
  peak fun a => intercept o d p q a + shift a x y

def frontier (o : Data n) (d : Rule n) (x y : ℝ) : ℝ :=
  1-x-y + envelope o d o.R o.S x y + envelope o d o.r o.s x y

variable {o : Data n} {p q N A : Marg n} {x y : ℝ} {d : Rule n} {w : Tab n}

theorem shift_bound (a : Mask) (r s x y : ℝ) :
    shift a r s + shift a x y ≤ max 0 (x+r) + max 0 (y+s) := by
  have h := add_le_add (pick_le a.1 (x+r)) (pick_le a.2 (y+s))
  rw [pick_add, pick_add] at h
  unfold shift
  linarith

theorem shift_attain (r s x y : ℝ) : ∃ a,
    shift a r s + shift a x y = max 0 (x+r) + max 0 (y+s) := by
  obtain ⟨b,h⟩ := pick_eq (x+r)
  obtain ⟨c,g⟩ := pick_eq (y+s)
  rw [pick_add] at h g
  refine ⟨⟨b,c⟩,?_⟩
  simp only [shift]; linarith

theorem envelope_lower (h : Nonneg w) (hr : row w = p-N) (hc : col w = q-A)
    (hN : Part o.u N) (hA : Part o.v A) (hd : ValidRule d) :
    total (row w) + envelope o d p q (pre N (edge n d)) (post A (d 0)) ≤ loss d w := by
  refine add_le_of_le_sub_left ?_
  apply peak_le
  intro a
  obtain ⟨k,hk⟩ := peak_eq (line o d p q a)
  have hn := lower_pre hN (min_le_right k.val (edge n d))
  have ha := lower_post hA (hd.mono (Fin.zero_le k))
  have hs := shift_bound a (leftOffset o d k) (rightOffset o d k) (pre N (edge n d)) (post A (d 0))
  unfold leftOffset rightOffset Data.X Data.Y at hs
  rw [show pre N (edge n d) + (pre o.u (min k.val (edge n d)) - pre o.u (edge n d)) = pre N (edge n d) - pre o.u (edge n d) + pre o.u (min k.val (edge n d)) by ring,
      show post A (d 0) + (post o.v (d k) - post o.v (d 0)) = post A (d 0) - post o.v (d 0) + post o.v (d k) by ring] at hs
  obtain ⟨j,hj,hjk⟩ := cap_spec hd k
  have hb := cut_le h j hd
  rw [hj,hjk] at hb
  have he := total_row w
  rw [hr,hc] at hb he
  rw [pre_sub,pre_sub] at hb
  change intercept _ _ _ _ _ + _ ≤ _
  rw [intercept,hk, line, hr, leftOffset, rightOffset, Data.X, Data.Y]
  have ha' : post (q-A) (d k) = total (q-A) - pre (q-A) (d k) := rfl
  rw [post_sub, pre_sub] at ha'
  linarith

theorem envelope_upper (hp : ∀ i, 0 ≤ (p-N) i) (hq : ∀ i, 0 ≤ (q-A) i)
    (he : total (p-N) = total (q-A)) (hd : ValidRule d)
    (hn : ∀ k ≤ edge n d, pre N k = max 0 (x - pre o.u (edge n d) + pre o.u k))
    (ha : ∀ k, d 0 ≤ k → k ≤ n+1 → post A k = max 0 (y - post o.v (d 0) + post o.v k)) :
    ∃ w, Nonneg w ∧ row w = p-N ∧ col w = q-A ∧
      loss d w ≤ total (p-N) + envelope o d p q x y := by
  rw [transport_iff hp hq he hd]
  intro k
  obtain ⟨a,h⟩ := shift_attain (leftOffset o d k) (rightOffset o d k) x y
  have h₁ : line o d p q a k ≤ intercept o d p q a := le_peak _ k
  have h₂ : intercept o d p q a + shift a x y ≤ envelope o d p q x y :=
    le_peak (fun b => intercept o d p q b + shift b x y) a
  unfold line at h₁
  have hn' := hn (min k.val (edge n d)) (min_le_right _ _)
  have ha' := ha (d k) (hd.mono (Fin.zero_le k)) (hd.top k)
  have hs : shift a (leftOffset o d k) (rightOffset o d k) + shift a x y =
      pre N (min k.val (edge n d)) + post A (d k) := by
    rw [h, hn', ha', leftOffset, rightOffset, Data.X, Data.Y]
    congr 2 <;> ring
  have hf := post_sub q A (d k)
  rw [show post (q-A) (d k) = total (q-A) - pre (q-A) (d k) from rfl] at hf
  have hcut := pre_mono hp (min_le_left k.val (edge n d))
  rw [pre_sub p N] at hcut
  linarith

end IV
