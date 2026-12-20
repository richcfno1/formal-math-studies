import Difference

open Finset
namespace Zigzag
noncomputable section

def T (B h d : Fn) : Fn := fun x y z =>
  B x y z + 4 * up x y z * d x y z - G x y z * h x y z

theorem test_T {B h d : Fn} (hb : Test B) (hh : Test h) (hd : Test d) :
    Test (T B h d) :=
  test_sub (hb.add (((Test.const 4).mul test_up).mul hd)) (test_G.mul hh)

theorem transport {f B h d : Fn}
    (spl : ∀ x y z, 0 ≤ x → 0 ≤ y →
      f x y z = f q 0 z + (x-q) * (L x * h x y z) + y * B x y z)
    (dif : ∀ x y z, 0 ≤ x → 0 ≤ y →
      h (x+4*y) y z = h x y z + 4*y*d x y z)
    {n : ℕ} (hn : 5 ≤ n) :
    E n f = f q 0 (r n) + t n * E n (T B h d) := by
  apply stein (h := h) hn
  intro x hx
  have hd : dn x (t n) (r n) = (x-q)*L x+t n*G x (t n) (r n)+up x (t n) (r n) :=
    sub_eq_iff_eq_add.mp (kernel _ _ _)
  rw [spl x _ _ hx (t_pos hn).le, dif x _ _ hx (t_pos hn).le, hd]
  unfold T
  ring

theorem reduction {f : Fn} (hf : Test f) :
    ∃ g : Fn, Test g ∧ ∀ n : ℕ, 5 ≤ n →
      E n f = f q 0 (r n) + t n * E n g := by
  obtain ⟨A,B,ha,hb,h⟩ := split_at hf
  have hh := ha.mul test_inv
  obtain ⟨d,hd,h'⟩ := difference hh
  refine ⟨_,test_T hb hh hd, fun n hn => transport ?_ h' hn⟩
  intro x y z hx hy
  have hl := (L_pos hx).ne'
  rw [h x y z hx hy]
  field_simp

theorem E_first {f : Fn} (hf : Test f) :
    ∃ c : ℝ, ∀ n : ℕ, 5 ≤ n → |E n f - f q 0 (r n)| ≤ c * t n := by
  obtain ⟨g,hg,h⟩ := reduction hf
  obtain ⟨c,hc⟩ := E_uniform hg
  refine ⟨c,fun n hn => ?_⟩
  rw [h _ hn,add_sub_cancel_left,abs_mul,abs_of_pos (t_pos hn),mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc _ hn) (t_pos hn).le

end
end Zigzag
