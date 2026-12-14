module
public import P.M34349
public import P.M39461

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {w528699 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] in
private theorem w533322 (w972207 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => ψ ⟨w (w972207 l), w907635 (w972207 l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) p) =
      ψ ⟨aeval (fun l => w (w972207 l)) p, w818307 w972207 p⟩ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (⟨aeval (fun l => w (w972207 l)) (C c), w818307 w972207 (C c)⟩ :
        w787058 x w) = algebraMap F (w787058 x w) (algebraMap k F c) := by
      apply Subtype.ext
      simp [IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    rw [hc, AlgHom.commutes, map_C, aeval_C,
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (w753350 Φ w w972207)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _).symm
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_X, aeval_X, ← map_mul]
    congr 1
    apply Subtype.ext
    simp

theorem w191278 (ω : w352902 ρ) (o : Fin (r + 1))
    (hx : w439130.V.w618655.w991101 T w528699 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
    (w441057 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, w078076 x w (w441057 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (w753350 Φ w w972207) (w753350 Φ w w972207))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, w441057 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      w282032 (hcU j) fun t =>
        (w531138.mp f.2).v282541 hx hw0 w738511 hw t⟩)
    (j : Fin d) (a : Fin ω.g) :
    (Θ j).liftKaehlerDifferential (∑ l, aeval (fun l => ψ ⟨w (w972207 l), w907635 (w972207 l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
        KaehlerDifferential.D (AlgebraicClosure F) (w753350 Φ w w972207)
          (ψ ⟨w (w972207 l), w907635 (w972207 l)⟩)) =
      ψ ⟨∑ t, w441057 j t * w639837 ω o w w972207 a t,
        w282032 (hcU j) fun t => w484064 ω o hx hw0 w738511 hw w972207 a t⟩ := by
  simp_rw [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, w533322 w972207 Φ ψ,
    hΘ, smul_eq_mul, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, w639837, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end w387988.w607049
