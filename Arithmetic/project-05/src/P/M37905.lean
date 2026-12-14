module
public import P.M66073

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999.w859968
open w439130.V.w052580

section w603376
variable {L : Type} [Field L] [Algebra ℚ L]

theorem w476745 [CharZero L] {ι : Type} (δ : Derivation ℚ L (Ω[L⁄ℚ])) {z : ι → L}
    (hz : ∀ i, δ (z i) = 0) {y : L} (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : δ y = 0 := by
  set F := IntermediateField.adjoin ℚ (Set.range z)
  have hF : ∀ c : F, δ (c : L) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact δ.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial F,
      δ (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) • δ y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_smul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hF c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, smul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply, ← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]
  have h := key (minpoly F y)
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F y))

theorem w531269 [CharZero L] (x y : L) (D₁ D₂ : Derivation ℚ L L)
    (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1)
    (halg : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![x, y])) z) (z : L) :
    KaehlerDifferential.D ℚ L z =
      D₁ z • KaehlerDifferential.D ℚ L x + D₂ z • KaehlerDifferential.D ℚ L y := by
  let δ : Derivation ℚ L (Ω[L⁄ℚ]) := KaehlerDifferential.D ℚ L -
    (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D ℚ L x)).compDer D₁ -
    (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D ℚ L y)).compDer D₂
  have hδ : ∀ w, δ w = KaehlerDifferential.D ℚ L w -
      (D₁ w • KaehlerDifferential.D ℚ L x + D₂ w • KaehlerDifferential.D ℚ L y) := fun w => by
    simp [δ, Derivation.coe_comp, sub_sub]
  have h0 : ∀ i, δ (![x, y] i) = 0 := fun i => by
    fin_cases i <;> simp [hδ, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  exact sub_eq_zero.1 ((hδ z).symm.trans (w476745 δ h0 (halg z)))

end w603376

private theorem w637607 {M : Type} (u v w : M) : Function.update ![u, v] 0 w = ![w, v] := by
  ext i; fin_cases i <;> rfl

private theorem w283035 {M : Type} (u v w : M) : Function.update ![u, v] 1 w = ![u, w] := by
  ext i; fin_cases i <;> rfl

section Alternating
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem w447934 (g : M [⋀^Fin 2]→ₗ[R] N) (P Q : M) (a b c d : R) :
    g ![a • P + b • Q, c • P + d • Q] = (a * d - b * c) • g ![P, Q] := by
  have w759290 : ∀ u u' v, g ![u + u', v] = g ![u, v] + g ![u', v] := fun u u' v => by
    rw [← w637607 u v (u + u'), g.map_update_add, w637607, w637607]
  have w570905 : ∀ u v v', g ![u, v + v'] = g ![u, v] + g ![u, v'] := fun u v v' => by
    rw [← w283035 u v (v + v'), g.map_update_add, w283035, w283035]
  have smul₀ : ∀ (r : R) u v, g ![r • u, v] = r • g ![u, v] := fun r u v => by
    rw [← w637607 u v (r • u), g.map_update_smul, w637607]
  have smul₁ : ∀ (r : R) u v, g ![u, r • v] = r • g ![u, v] := fun r u v => by
    rw [← w283035 u v (r • v), g.map_update_smul, w283035]
  have w118672 : ∀ u, g ![u, u] = 0 := fun u => g.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have swap : g ![Q, P] = -g ![P, Q] := by
    have := g.map_swap ![P, Q] (i := 0) (j := 1) (by decide)
    rw [← this]
    congr 1
    ext i; fin_cases i <;> rfl
  rw [w759290, w570905, w570905, smul₀, smul₀, smul₀, smul₀, smul₁, smul₁, smul₁, smul₁, w118672, w118672, swap]
  module

end Alternating

section Wedge
variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]

theorem w821819 (x y : L) (D₁ D₂ : Derivation ℚ L L) (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1)
    (halg : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![x, y])) z) (u v : L) :
    w172914 ℚ 2 ![u, v] = (D₁ u * D₂ v - D₂ u * D₁ v) • w172914 ℚ 2 ![x, y] := by
  have hw : ∀ a b : L, w172914 ℚ 2 ![a, b] =
      exteriorPower.ιMulti L 2 ![KaehlerDifferential.D ℚ L a, KaehlerDifferential.D ℚ L b] := fun a b => by
    unfold w172914
    congr 1
    ext i; fin_cases i <;> rfl
  rw [hw, hw, w531269 x y D₁ D₂ hd halg u, w531269 x y D₁ D₂ hd halg v, w447934]

def w095720 (D₁ D₂ : Derivation ℚ L L) : ⋀[L]^2 (Ω[L⁄ℚ]) →ₗ[L] L :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential]))

theorem w687660 (D₁ D₂ : Derivation ℚ L L) (u v : L) :
    w095720 D₁ D₂ (w172914 ℚ 2 ![u, v]) = D₁ u * D₂ v - D₂ u * D₁ v := by
  unfold w095720 w172914
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply]
  show Matrix.det (Matrix.of fun i => (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential])
    ((KaehlerDifferential.D ℚ L) (![u, v] i))) = _
  rw [Matrix.det_fin_two]
  simp [Derivation.liftKaehlerDifferential_comp_D]

theorem w119602 (x y : L) (D₁ D₂ : Derivation ℚ L L)
    (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1) (m : ℕ) (c : L) (hc : c ≠ 0) :
    c • (PiTensorProduct.tprod L fun _ : Fin m => w172914 ℚ 2 ![x, y] : w187923 ℚ L 2 m) ≠ 0 := by
  intro h
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra L (Fin m) L).compLinearMap
    fun _ => w095720 D₁ D₂)) h
  rw [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, map_zero] at this
  simp only [w687660, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, mul_one, mul_zero, sub_zero,
    Finset.prod_const_one, smul_eq_mul] at this
  exact hc this

theorem w107401 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : ℕ) (j : R) (W : M) :
    (PiTensorProduct.tprod R fun _ : Fin m => j • W) = j ^ m • PiTensorProduct.tprod R fun _ : Fin m => W := by
  rw [show (fun _ : Fin m => j • W) = fun i => (fun _ => j) i • (fun _ => W) i from rfl,
    MultilinearMap.map_smul_univ]
  simp

end Wedge

end w439130.v648205.w308999.w859968
