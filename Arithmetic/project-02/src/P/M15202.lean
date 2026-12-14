module
public import P.M30960

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

private theorem w085165 {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {w972207 : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)} (c : F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (w975090 F d)
      (Φ (algebraMap F (MvPowerSeries T F) c)) ∈ w753350 Φ w w972207 := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (w975090 F d)]
  exact IntermediateField.algebraMap_mem _ _

private theorem w833765 {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {w972207 : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)}
    (hw : ∀ i, algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (w975090 F d)
      (Φ (w i)) ∈ w753350 Φ w w972207) (P : MvPolynomial ι F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (w975090 F d)
      (Φ (aeval w P)) ∈ w753350 Φ w w972207 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact w085165 a
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, aeval_X]
    exact mul_mem hp (hw i)

theorem w614906 {ι T F : Type} [Field F] {r d : ℕ} {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (w972207 : Fin (r + 1) → ι) (w178794 : ι) (hcov : ∀ i, i = w178794 ∨ ∃ l, i = w972207 l)
    (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w120671 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f)) :
    ∃ ψ : w787058 x w →ₐ[F] w753350 Φ w w972207,
      ∀ f, (ψ f : w975090 F d) = algebraMap _ (w975090 F d) (Φ f) := by
  set A := MvPowerSeries (Fin d) (AlgebraicClosure F)
  set M := w975090 F d
  have hmem : ∀ i, algebraMap A M (Φ (w i)) ∈ w753350 Φ w w972207 := by
    intro i
    rcases hcov i with rfl | ⟨l, rfl⟩
    · rw [w162378]
      exact w085165 _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hreg : ∀ f : w787058 x w, algebraMap A M (Φ f) ∈ w753350 Φ w w972207 := by
    rintro ⟨f, G, H, hH, hGH⟩
    have w613953 : algebraMap A M (Φ (aeval w H)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A M)]
      intro h0
      have hc := w120671 (aeval w H)
      rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
        at hc
      apply hH
      rw [← w917511 hw0 (f := aeval w H) (G := H) (H := 1)
        (by simp), hc, zero_mul]
    have hq : algebraMap A M (Φ f) =
        algebraMap A M (Φ (aeval w G)) / algebraMap A M (Φ (aeval w H)) := by
      rw [eq_div_iff w613953, ← map_mul, ← map_mul, hGH]
    change algebraMap A M (Φ f) ∈ _
    rw [hq]
    exact div_mem (w833765 hmem G) (w833765 hmem H)
  refine ⟨{ toFun := fun f => ⟨algebraMap A M (Φ f), hreg f⟩
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, fun f => rfl⟩
  · ext; simp
  · intro f g; ext; simp
  · ext; simp
  · intro f g; ext; simp
  · intro c; ext
    simp only [Subalgebra.coe_algebraMap, AlgHom.commutes]
    rw [← IsScalarTower.algebraMap_apply]
    rfl

end w387988.w607049
