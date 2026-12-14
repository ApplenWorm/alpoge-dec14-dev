import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

section w515428
open AlgebraicGeometry

theorem w851162 {K : Type} [Field K] (W : ValuationSubring K) {s : K}
    (hs : s ≠ 0) (h1 : s ∈ W) (h2 : s⁻¹ ∈ W) : W.valuation s = 1 := by
  have hu : IsUnit (⟨s, h1⟩ : W) :=
    ⟨⟨⟨s, h1⟩, ⟨s⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hs),
      Subtype.ext (inv_mul_cancel₀ hs)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

theorem w224156 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' v124024 U) : genericPoint X ∈ U := by
  have h1 : (1 : K) ∈ (B : Set K) := B.one_mem
  rw [hB] at h1
  obtain ⟨f, ⟨h, _, _⟩, _⟩ := h1
  exact h

theorem w091445 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' v124024 U) (W : ValuationSubring K) (w739831 : (B : Set K) ⊆ W) :
    v124024 U ⊆ (W.comap e.toRingHom : Set X.functionField) := by
  intro f hf
  rw [SetLike.mem_coe, ValuationSubring.mem_comap]
  exact w739831 (hB ▸ ⟨f, hf, rfl⟩)

end w515428

theorem w515428 : w101337 := by
  intro hC hS hE R K _ _ _ X _ t _ _ e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
    (c.1 : Set K) = e '' v124024 U ∧ w449565 c.1 c.2}, ⟨?_, ?_, ?_⟩⟩
  · rintro c ⟨U, -, -, h⟩
    exact h
  · intro W hW
    have hO : ∀ a, v996365 t a ∈ W.comap e.toRingHom := fun a => by
      rw [ValuationSubring.mem_comap]
      show e (v996365 t a) ∈ W
      rw [he]
      exact hW a
    obtain ⟨x, hx, -⟩ := hC R X t _ hO
    obtain ⟨U, B, z, hxU, hU, hB, hc⟩ := hE R K X t e he x
    refine ⟨(B, z), ⟨U, hU, hB, hc⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' v124024 U := hB ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hgen := w224156 e hB
    have hfx : f ∈ w461946 x := ((hS R X t U hgen).2.1 f).1 hf x hxU
    exact ValuationSubring.mem_comap.1 (hx.1 hfx)
  · rintro W c ⟨U, hU, hB, -⟩ c' ⟨U', hU', hB', -⟩ w673740 w210726 b hb
    have g := w224156 e hB
    have g' := w224156 e hB'
    have hsU := w091445 e hB W w673740
    have w866917 := w091445 e hB' W w210726
    have hO : ∀ a, v996365 t a ∈ W.comap e.toRingHom := fun a =>
      hsU ((hS R X t U g).1 a)
    obtain ⟨x, hxU, hx⟩ := ((hS R X t U g).2.2 hU).2 _ hsU
    obtain ⟨x', w181987, hx'⟩ := ((hS R X t U' g').2.2 hU').2 _ w866917
    have hxx : x' = x := (hC R X t _ hO).unique hx' hx
    subst hxx
    have hb' : b ∈ e '' v124024 U' := hB' ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hfx : f ∈ w461946 x' := ((hS R X t U' g').2.1 f).1 hf x' w181987
    obtain ⟨s, hs, hs0, hsi, w827350⟩ := ((hS R X t U g).2.2 hU).1 x' hxU f hfx
    have w162504 : e s ∈ (c.1 : Set K) := hB ▸ ⟨s, hs, rfl⟩
    have w099450 : e (s * f) ∈ (c.1 : Set K) := hB ▸ ⟨s * f, w827350, rfl⟩
    refine ⟨e s, w162504, ?_, by rw [← map_mul]; exact w099450⟩
    refine w851162 W (by simpa using hs0) (w673740 w162504) ?_
    rw [← map_inv₀]
    exact ValuationSubring.mem_comap.1 (hx'.1 hsi)

end w439130.w285463
