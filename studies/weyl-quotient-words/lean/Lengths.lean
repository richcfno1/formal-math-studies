import Corridor

/-! Exact attainable lengths for every surviving set of columns and displacement. -/

namespace WeylWalk
open Step

def ups (n : ℕ) : Word := List.replicate n U
def downs (n : ℕ) : Word := List.replicate n D

def Shape (w : Word) (l h s : ℤ) : Prop := dip w = l ∧ rise w = h ∧ net w = s

def shortest (l h s : ℤ) := 2 * (l + h) - |s|

theorem cost_bound (w : Word) :
    shortest (dip w) (rise w) (net w) ≤ (w.length : ℤ) := by
  unfold shortest
  induction w with
  | nil => simp [net,dip,rise]
  | cons a w ih =>
    have := extrema w
    cases a <;> simp only [dip,rise,delta,net,List.length_cons,abs_eq_max_neg] at * <;> omega

theorem parity (w : Word) : 2 ∣ (w.length : ℤ) - net w := by
  induction w with
  | nil => simp [net]
  | cons a w ih =>
    cases a <;> simp only [net,delta,List.length_cons] <;> omega

theorem no_movement {w : Word} (e : dip w + rise w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons s w =>
    have h := extrema w
    cases s <;> simp only [dip,rise,delta] at e <;> omega

theorem up_shape (n : ℕ) : Shape (ups n) 0 n n := by
  unfold Shape ups
  induction n with
  | zero => simp [dip,rise,net]
  | succ n ih => rw [List.replicate_succ,dip,net,rise,delta]; omega

theorem down_shape (n : ℕ) : Shape (downs n) n 0 (-n) := by
  unfold Shape downs
  induction n with
  | zero => simp [dip,rise,net]
  | succ n ih => rw [List.replicate_succ,dip,net,rise,delta]; omega

def route (l h s : ℤ) : Word :=
  if 0 ≤ s then downs l.toNat ++ ups (l+h).toNat ++ downs (h-s).toNat
  else ups h.toNat ++ downs (l+h).toNat ++ ups (l+s).toNat

theorem route_data {l h s : ℤ} (hl : 0 ≤ l) (hh : 0 ≤ h) (hs : -l ≤ s) (ht : s ≤ h) :
    Shape (route l h s) l h s ∧ ((route l h s).length : ℤ) = shortest l h s := by
  have u (n : ℕ) := up_shape n
  have d (n : ℕ) := down_shape n
  have fu (n) : (ups n).length = n := List.length_replicate ..
  have fd (n) : (downs n).length = n := List.length_replicate ..
  unfold route Shape shortest
  split
  · have a := d l.toNat
    have b := u (l+h).toNat
    have c := d (h-s).toNat
    unfold Shape at a b c
    simp only [dip_append,rise_append,net_append,List.length_append,fu,fd,abs_eq_max_neg]
    omega
  · have a := u h.toNat
    have b := d (l+h).toNat
    have c := u (l+s).toNat
    unfold Shape at a b c
    simp only [dip_append,rise_append,net_append,List.length_append,fu,fd,abs_eq_max_neg]
    omega

theorem pad {l h s : ℤ} {w : Word} (hw : Shape w l h s) (hp : 0 < l+h) (t : ℕ) :
    ∃ v, Shape v l h s ∧ v.length = w.length + 2*t := by
  induction t with
  | zero => exact ⟨w,hw,by simp⟩
  | succ t ih =>
    obtain ⟨v,hv,he⟩ := ih
    have := extrema v
    unfold Shape at hv
    by_cases hl : 0 < l
    · refine ⟨D :: U :: v, ?_,by simp;omega⟩
      simp only [Shape, dip,rise,net,delta]; omega
    refine ⟨U :: D :: v, ?_, by simp;omega⟩
    simp only [Shape, dip,rise,net,delta]; omega

theorem lengths {p : ℕ} (hp : p.Prime) (l h s k : ℤ) :
    (∃ w : Word, Active p w ∧ Shape w l h s ∧ (w.length : ℤ) = k) ↔
    0 ≤ l ∧ 0 ≤ h ∧ -l ≤ s ∧ s ≤ h ∧ l+h < p ∧
      (l+h = 0 → k = 0) ∧ shortest l h s ≤ k ∧ 2 ∣ k-s := by
  constructor
  · rintro ⟨w,hw,⟨rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨a,b,c,d⟩ := extrema w
    exact ⟨a,b,c,d,(active_iff hp).mp hw,fun he => by simp [no_movement he],
      cost_bound w,parity w⟩
  rintro ⟨hl,hh,hs,ht,ha,hz,hk,he⟩
  obtain ⟨hw,hm⟩ := route_data hl hh hs ht
  have h₁ (v) (hv : Shape v l h s) : Active p v := by
    rw [active_iff hp,hv.1,hv.2.1]
    exact ha
  by_cases e : l+h = 0
  · refine ⟨_,h₁ _ hw,hw,?_⟩
    rw [hm,hz e,shortest,abs_eq_max_neg]
    omega
  obtain ⟨v,hv,hk'⟩ := pad hw (by omega) ((k-shortest l h s)/2).toNat
  refine ⟨v,h₁ v hv,hv,?_⟩
  rw [hk']
  unfold shortest at *
  rw [abs_eq_max_neg] at *
  omega

end WeylWalk
