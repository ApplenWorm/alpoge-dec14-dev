module
public import P.M50894
public import P.M41847
public import P.M31777

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {w528699 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem w578693 (hx : w439130.V.w618655.w991101 T w528699 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι) (w441057 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, w078076 x w (w441057 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w355875 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, w441057 j t * MvPowerSeries.pderiv t f))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207)
    (hψ : ∀ f, (ψ f : w975090 F d) = algebraMap _ (w975090 F d) (Φ f)) :
    ∃ Θ : Fin d → Derivation (AlgebraicClosure F) (w753350 Φ w w972207) (w753350 Φ w w972207), ∀ j f,
      Θ j (ψ f) = ψ ⟨∑ t, w441057 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        w282032 (hcU j) fun t =>
          (w531138.mp f.2).v282541 hx hw0 w738511 hw t⟩ := by
  classical
  choose D hD using fun j : Fin d =>
    w979260 (MvPowerSeries.pderiv (R := AlgebraicClosure F) j)
  have hgen : ∀ j (f : w787058 x w),
      D j (algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (w975090 F d) (Φ f)) =
        (ψ ⟨∑ t, w441057 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          w282032 (hcU j) fun t =>
            (w531138.mp f.2).v282541 hx hw0 w738511 hw t⟩ : w975090 F d) := by
    intro j f
    rw [hD, w355875, hψ]
  have hS : ∀ j, ∀ s ∈ Set.range fun l => algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F))
      (w975090 F d) (Φ (w (w972207 l))), D j s ∈ w753350 Φ w w972207 := by
    rintro j _ ⟨l, rfl⟩
    rw [hgen j ⟨w (w972207 l), w907635 _⟩]
    exact (ψ _).2
  choose Θ hΘ using fun j => w497351 (D j) (hS j)
  refine ⟨Θ, fun j f => Subtype.ext ?_⟩
  rw [hΘ, hψ]
  exact hgen j f

end w387988.w607049
