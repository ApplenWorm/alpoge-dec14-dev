module
public import P.M33429

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField MvPolynomial

theorem w217461 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r)
    {σ F : Type} [Field F] [Algebra k F]
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval u p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [w654995]
  exact MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPowerSeries σ F)) u p

theorem w158374 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r)
    {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) {σ F : Type} [Field F]
    [Algebra k F] (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (ν : Fin Z.n → σ)
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries σ F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.v489398 ω a (Z.D s)) =
      algebraMap _ _ (∑ l, aeval u (ω.c a Z.o l) * MvPowerSeries.pderiv (ν s) (u l)) := by
  simp only [v963597.v489398, map_sum, map_mul, w217461 Z e u w654995, w070465 s _ _ (w654995 _)]

end w387988.w607049.w782690
