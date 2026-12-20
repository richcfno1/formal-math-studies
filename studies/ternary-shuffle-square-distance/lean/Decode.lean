import Records
namespace Twins
open Finset
variable {r M L i : ℕ} {u : ℕ → Bool} {X Y : Input r M}

theorem Record.where_omitted (q : Record u X) (h : i+1<r) (g : r+i∉q.spine) :
    q.d i=0 := by
  apply q.omitted h
  intro a
  exact g (mem_union_right _ (mem_image_of_mem _ a))

theorem Record.retrieve {q : Record u X} {p : Record u Y}
    (e : q.spine = p.spine) (z : ∀ j ∈ q.spine, q.data j=p.data j)
    (h : i+1<r) : q.d i=p.d i := by
  by_cases a : r+i ∈ q.spine
  · have t := z _ a
    simpa [Record.data] using t
  rw [q.where_omitted h a,p.where_omitted h (by rw [←e]; exact a)]

theorem Record.same_degree {q : Record u X} {p : Record u Y}
    (size : q.c.k=p.c.k)
    (x : ∀ j, j<q.c.k → q.c.x j=p.c.x j) (y : ∀ j, j<q.c.k → q.c.y j=p.c.y j)
    (z : ∀ j ∈ q.spine, q.data j=p.data j) (i : ℕ) :
    degree q.c q.w i = degree p.c p.w i := by
  have w : ∀ j, j<q.c.k → q.w j=p.w j := by
    intro j h
    have g := z j (mem_union_left _ (mem_range.mpr h))
    have l := h.trans_le q.c.size
    simpa [Record.data,l] using g
  rw [degree,degree,←size,weight_eq x w,weight_eq y w]

theorem unpack {q : Record u X} {p : Record u Y} {h : 0<M}
    (d : q.spine.card≤L) (e : q.pack L h = p.pack L h) : X=Y := by
  simp only [Record.pack,Prod.mk.injEq] at e
  have x := shifted_eq q.c.xm p.c.xm (bits_eq (shifted_sub q.c.size q.c.xr)
    (shifted_sub p.c.size p.c.xr) e.1)
  have y := shifted_eq q.c.ym p.c.ym (bits_eq (shifted_sub q.c.size q.c.yr)
    (shifted_sub p.c.size p.c.yr) e.2.1)
  have t := bits_eq q.bounds p.bounds e.2.2.1
  have w := p.width
  have f := e.2.2.2
  rw [← t] at w f
  have z := packed_eq d q.width w f
  funext i
  have b := q.balance i
  rw [Record.same_degree x.1 x.2 y.2 z,Record.retrieve t z (by omega),p.balance] at b
  exact Fin.ext (by omega)

theorem insufficient (u : ℕ → Bool) (h : 0<M)
    (small : 2^(6*r) * (2*M)^L < M^(r-1)) :
    ∃ X : Input r M, ∀ q : Record u X, L < q.spine.card := by
  by_contra! b
  choose q f using b
  have inj : Function.Injective (fun X => (q X).pack L h) := by
    intro X Y e
    exact unpack (f X) e
  have g := Fintype.card_le_of_injective _ inj
  simp only [Input,Parcel,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] at g
  rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,show 2*r+2*r+2*r=6*r by omega] at g
  exact small.not_ge g

end Twins
