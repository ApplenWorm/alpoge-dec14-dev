import P.M13139
import P.M43181

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w228282.w882381
open w810138 w228282.C Filter Topology MvPolynomial Matrix
open w810138.F (w357546 v343061)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : w486896) (l : w326116) (f : w920562) {𝒯 : Finset (Finset (w529675 g M))} (b : w521616 g r M 𝒯) {𝔩 : Lie (g + r)} {T : w300491 (g + r)}
include l f in
theorem _root_.w740358.w511153 {w568087 : ℕ} (lb : w740358.w084172 w568087) (g : ℕ) : w056784.w054713 w568087 g fun M => ∀ r (𝔩 : Lie (g + r)) T, w496948 𝔩 T → ∃ s, ∀ z ∈ w982834 g r,
    (∀ f ∈ w357546 (co M), (∀ y ∈ v460018 𝔩 T, f y = 0) → f z = 0) → ∃ δ : w467740 (g + r), (w496948 𝔩 (v089970 δ.1 s) ∧ w457948 𝔩 (v089970 δ.1 s) = w457948 𝔩 T) ∧
      ∃ γ ∈ w457624 g r M, v089970 γ.1 z ∈ v460018 𝔩 (v089970 δ.1 s) := w056784.w054713.mono (lb.pair g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.w556812 g r).2.1
  have m := (q T n.1).1.w682124 l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : v482476 g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.w862524 g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, w087246, w105579⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, w915672⟩ := (w105579 z hz s s2.1).1 fun P hP => (w087246 P hP).2.elim fun k hk =>
    h _ (v892529 (co M) (co M s) hk) fun y hy => (w105579 y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [v834731, v834731]
      exact ⟨m.w784722.1 (w208748 le T hy), s2, ((l.w077218 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.w077218 g r 𝔩 _ ((((l.w556812 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.w731507 l).trans inf_le_right))).2.1 _ w915672
  have e := (l.w536013 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 w915672 c2).2.1
  rw [s2.w796677 l c2, m.w796677 l c1, ← (l.w536013 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (w529582 𝔩 c1.1)⟩
end w228282.w882381
end
noncomputable section
namespace w228282.w882381
open w810138 w228282.C Filter Topology MvPolynomial Matrix
open w810138.F (w357546 v343061)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open w175273.w323815 (w768924 v169393 v500975 v930430 w038195)
theorem _root_.w740358.w158399 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w175273.w481439) : w740358.w653414 w568087 := fun g => w056784.w054713.mono (w056784.w054713.v873474 (lb.good g) (w740358.w511153 a.l a.b lb g)) fun M _ ⟨⟨c, 𝒯, hg⟩, w321856⟩ r 𝔩 T n => by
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
end
