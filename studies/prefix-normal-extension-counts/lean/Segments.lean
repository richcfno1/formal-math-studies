import Envelope

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {w v x y : Word} {i j t m r a b k q : ℕ} {U V : Finset Word}

def cat (U V : Finset Word) : Finset Word :=
  (U ×ˢ V).image fun z => z.1 ++ z.2

theorem cat_mem : x ∈ cat U V ↔ ∃ y ∈ U, ∃ z ∈ V, y++z=x := by
  simp [cat,and_assoc]

theorem cat_size (hu : ∀ x ∈ U, x.length=a) : (cat U V).card = U.card * V.card := by
  rw [cat,card_image_of_injOn,card_product]
  intro x hx y hy h
  have a := hu _ (mem_product.mp hx).1
  have b := hu _ (mem_product.mp hy).1
  exact Prod.ext (List.append_inj h (a.trans b.symm)).1 (List.append_inj h (a.trans b.symm)).2

def G (w : Word) (m : ℕ) := (good w m).card

theorem G_pos (w : Word) (m : ℕ) : 0 < G w m :=
  card_pos.mpr ⟨zeros m,mem_good.mpr ⟨zeros_len m,fits_zeros _ _⟩⟩
theorem G_upper (w : Word) (m : ℕ) : G w m ≤ 2^m := by
  rw [← card_words]
  exact card_filter_le _ _
theorem G_sub (w : Word) (a b : ℕ) : G w (a+b) ≤ G w a * G w b := by
  have e : (cat (good w a) (good w b)).card = G w a * G w b :=
    cat_size (fun x h => (mem_good.mp h).1)
  rw [← e]
  apply card_le_card
  intro x hx
  obtain ⟨hl,hf⟩ := mem_good.mp hx
  exact cat_mem.mpr ⟨x.take a,mem_good.mpr ⟨by simp [hl],hf.take _⟩,
    x.drop a,mem_good.mpr ⟨by simp [hl],hf.drop _⟩,List.take_append_drop _ _⟩

theorem G_pow (w : Word) (m k : ℕ) : G w (k*m) ≤ (G w m)^k := by
  induction k with
  | zero => simpa using G_upper w 0
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (G_sub _ _ _).trans (Nat.mul_le_mul_right _ ih)

theorem G_lower (w : Word) (a b : ℕ) :
    G w a * G w b ≤ G w (a+(w.length+b)) := by
  let pad := (good w b).image (fun x => zeros w.length ++ x)
  have e : pad.card = G w b := card_image_of_injective _ (by
    intro x y h
    exact List.append_inj_right h rfl)
  rw [← e,show G w a = (good w a).card from rfl,← cat_size
    (fun x (h : x∈good w a) => (mem_good.mp h).1)]
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := cat_mem.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨ly,fy⟩ := mem_good.mp hy
  obtain ⟨lt,ft⟩ := mem_good.mp ht
  exact mem_good.mpr ⟨by simp [ly,lt],fy.sep ft le_rfl⟩

def part (x : Word) (a q : ℕ) := (x.drop a).take q
def mark (x p : Word) (a : ℕ) := x.take a ++ (p ++ x.drop (a+p.length))

theorem part_len (h : a+q ≤ x.length) : (part x a q).length=q := by
  simp [part]
  omega
theorem mark_len {p : Word} (h : a+p.length ≤ x.length) :
    (mark x p a).length=x.length := by
  simp [mark]
  omega
theorem part_mark {p : Word} (h : a+p.length ≤ x.length) :
    part (mark x p a) a p.length = p := by
  have l : (x.take a).length = a := by simp; omega
  simp only [part,mark]
  rw [show (x.take a ++ (p++x.drop (a+p.length))).drop a = p++x.drop (a+p.length) by
    simpa only [l] using (List.drop_left (l₁ := x.take a) (l₂ := p++x.drop (a+p.length)))]
  exact List.take_left

theorem part_before {p : Word} (h : a+q ≤ b) (l : b ≤ x.length) :
    part (mark x p b) a q = part x a q := by
  rw [part,List.take_drop,mark,List.take_append_of_le_length
    (show a+q ≤ (x.take b).length by simp; omega),List.take_take,min_eq_left h,
    part,List.take_drop]

theorem mark_recover {p : Word} (hx : a+p.length ≤ x.length) (hy : a+p.length ≤ y.length)
    (h : mark x p a = mark y p a) (e : part x a p.length = part y a p.length) : x=y := by
  obtain ⟨b,c⟩ := List.append_inj h (by simp; omega)
  have d := List.append_inj_right c rfl
  have z : x.drop a = y.drop a := by
    simpa only [part,List.take_append_drop] using
      congrArg₂ (fun (u v : Word) => u++v) e (show (x.drop a).drop p.length=(y.drop a).drop p.length by
        simpa only [List.drop_drop] using d)
  simpa only [List.take_append_drop] using congrArg₂ (fun (u v : Word) => u++v) b z

end
end Prefix
