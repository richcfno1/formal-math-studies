import Packing

/-! A layout prescribes the lengths of the two monochromatic stars in each layer.
The two preceding lengths must fit into the corresponding new stars.
AB and CD are the two colors. BA and DC reverse the roles of the two centers. -/
namespace Galaxy

inductive Layout : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | zero {a b c d} : Layout 0 0 0 a b c d
  | AB {k x y a b c d u v} :
      Layout k x y a b c d → x ≤ u → y ≤ v → u+v = k+1 →
      Layout (k+1) u v (a+u) (b+v) c d
  | BA {k x y a b c d u v} :
      Layout k x y a b c d → x ≤ u → y ≤ v → u+v = k+1 →
      Layout (k+1) u v (a+v) (b+u) c d
  | CD {k x y a b c d u v} :
      Layout k x y a b c d → x ≤ u → y ≤ v → u+v = k+1 →
      Layout (k+1) u v a b (c+u) (d+v)
  | DC {k x y a b c d u v} :
      Layout k x y a b c d → x ≤ u → y ≤ v → u+v = k+1 →
      Layout (k+1) u v a b (c+v) (d+u)

variable {k x y a b c d u v : ℕ}

theorem Layout.ab (h : Layout k x y a b c d) : Layout k x y b a c d := by
  induction h with
  | zero => exact .zero
  | AB _ i j t ih => exact .BA ih i j t
  | BA _ i j t ih => exact .AB ih i j t
  | CD _ i j t ih => exact .CD ih i j t
  | DC _ i j t ih => exact .DC ih i j t

theorem Layout.cd (h : Layout k x y a b c d) : Layout k x y a b d c := by
  induction h with
  | zero => exact .zero
  | AB _ i j t ih => exact .AB ih i j t
  | BA _ i j t ih => exact .BA ih i j t
  | CD _ i j t ih => exact .DC ih i j t
  | DC _ i j t ih => exact .CD ih i j t

theorem Layout.flip (h : Layout k x y a b c d) : Layout k x y c d a b := by
  induction h with
  | zero => exact .zero
  | AB _ i j t ih => exact .CD ih i j t
  | BA _ i j t ih => exact .DC ih i j t
  | CD _ i j t ih => exact .AB ih i j t
  | DC _ i j t ih => exact .BA ih i j t

def Fits (k a b c d : ℕ) := ∃ x y, Layout k x y a b c d

theorem Fits.ab (h : Fits k a b c d) : Fits k b a c d := by
  obtain ⟨x,y,h⟩ := h; exact ⟨x,y,h.ab⟩

theorem Fits.cd (h : Fits k a b c d) : Fits k a b d c := by
  obtain ⟨x,y,h⟩ := h; exact ⟨x,y,h.cd⟩

theorem Fits.flip (h : Fits k a b c d) : Fits k c d a b := by
  obtain ⟨x,y,h⟩ := h; exact ⟨x,y,h.flip⟩

theorem Pure.layout (h : Pure k a b c d) : Layout k k 0 a b c d := by
  induction h with
  | zero => exact .zero
  | A _ ih => exact .AB ih (Nat.le_succ _) le_rfl rfl
  | B _ ih => exact .BA ih (Nat.le_succ _) le_rfl rfl
  | C _ ih => exact .CD ih (Nat.le_succ _) le_rfl rfl
  | D _ ih => exact .DC ih (Nat.le_succ _) le_rfl rfl

theorem Pure.fits (h : Pure k a b c d) : Fits k a b c d := ⟨_,_,h.layout⟩

theorem Layout.raise (h : Layout k x y a b c d) (i : a ≤ u) (j : b ≤ v) :
    Layout k x y u v c d := by
  induction h generalizing u v with
  | zero => exact .zero
  | @AB k x y a b c d s t _ l m n ih =>
    have q := Layout.AB (ih (u := u-s) (v := v-t) (by omega) (by omega)) l m n
    rwa [Nat.sub_add_cancel (by omega : s ≤ u),Nat.sub_add_cancel (by omega : t ≤ v)] at q
  | @BA k x y a b c d s t _ l m n ih =>
    have q := Layout.BA (ih (u := u-t) (v := v-s) (by omega) (by omega)) l m n
    rwa [Nat.sub_add_cancel (by omega : t ≤ u),Nat.sub_add_cancel (by omega : s ≤ v)] at q
  | CD _ l m n ih => exact .CD (ih i j) l m n
  | DC _ l m n ih => exact .DC (ih i j) l m n

theorem Fits.raise {a' b' c' d'} (h : Fits k a b c d) (i : a ≤ a') (j : b ≤ b')
    (l : c ≤ c') (m : d ≤ d') : Fits k a' b' c' d' := by
  obtain ⟨x,y,p⟩ := h
  exact ⟨x,y,((p.raise i j).flip.raise l m).flip⟩

end Galaxy
