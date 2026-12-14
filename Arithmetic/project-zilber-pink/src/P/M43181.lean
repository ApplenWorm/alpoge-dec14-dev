import P.M21702
import P.M85809
import P.M56004

set_option autoImplicit false
noncomputable section
namespace w228282.w882381
open w810138 w228282.C Filter Topology MvPolynomial Matrix
open w810138.F (w357546 v343061)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w175273.w323815 (w768924 v169393 v500975 v930430 w038195)
theorem w158399 (a : w175273.w481439) : w175273.w653414 := fun g => w143928.mono (w228282.w143928.v873474 (a.b.w043067 g) (w511153 a.l a.b g)) fun M _ ⟨⟨c, 𝒯, hg⟩, w321856⟩ r 𝔩 T n => by
  have b := a.b.w860498 g r M c 𝒯 hg
  obtain ⟨⟨w942810, w097175⟩, -⟩ := a.b.w409611 g r M c 𝒯 hg
  obtain ⟨s, w321856⟩ := w321856 r 𝔩 T n
  have hW : v460018 𝔩 T ⊆ w982834 g r := fun _ h => h.1
  have : Countable (w467740 (g + r)) := have : Countable (v460876 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, w067778, r1⟩ := w768924 a.G a.k w097175 hW (m := w457948 𝔩 T) (fun δ : {δ : w467740 (g + r) // w496948 𝔩 (v089970 δ.1 s) ∧ w457948 𝔩 (v089970 δ.1 s) = w457948 𝔩 T} =>
    v460018 𝔩 (v089970 δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.w447628 g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, w513605 a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := w321856 z h.1 h.2; ⟨⟨δ, d⟩, _, e, w203803 (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.w447628 g r 𝔩 T n
  obtain ⟨v, f, -⟩ := v169393 a.G a.k w097175 hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (w513605 a.b h) (w729444 a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := w115587 a.G a.l b n (fun s k => w175273.w129794.w053236 a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := v500975 K2 (fun x u => w875545 b (K1 u).1) (fun c => (w861529 a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, w175273.w323815.w849590 (w175273.w323815.w854379 p q0) h0 ((funext fun i => (C.w909157 p c i).symm).trans e)⟩) K w067778 r1
  refine (congrArg (F.v556251 (w982834 g r) (w357546 (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact w038195 ⟨hy.1, fun _ _ e => e y hy⟩ (w893910 a.G a.l (w822929 a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end w228282.w882381
