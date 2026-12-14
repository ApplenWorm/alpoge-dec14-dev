import Mathlib
import P.M56058
import P.M23559
import P.M88666
import P.M49594

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w799779

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem w124476 {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem w308340 (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, MvPolynomial.pderiv_X]

theorem w804495 (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, w308340 n]

theorem w886386 (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, w804495, ih]

theorem w332875 {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : w550267 ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    w886386, MvPolynomial.aeval_map_algebraMap]

theorem w135425 {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem w433568 (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : w550267 ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from w394524 ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem w977243 {F : Type} [Field F] [NumberField F] (N M : ℕ) (w702372 : F) (y : Fin 5 → F)
    (w350877 : Core.w426908 y M) (hy0 : y 0 = w702372) (w311327 w339267 w426655 : PowerSeries F) (w072807 : Fin 5 → PowerSeries F)
    (w326389 : w311327 = PowerSeries.C w702372 + PowerSeries.X)
    (hT : (w651222 (w061356 w311327)).toAffine.Nonsingular (w061356 w339267) (w061356 w426655))
    (w472461 : addOrderOf (Point.some _ _ hT) = N) (w443466 : 5 ≤ N)
    (w713334 : ∀ i, w061356 (w072807 i) = w219778 (w061356 w311327) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (w836823 : ∀ i, w072807 i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := w061356 w311327
  let w740717 : (w651222 ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have w822889 : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C w702372 + Polynomial.X) = ℓ := by
      simp only [g, ℓ, w326389, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C w702372 + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, w822889, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, w061356 w339267, w061356 w426655}
  have w021025 : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : w061356 w339267 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have w716559 : w061356 w426655 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, w021025⟩
  let w274113 : E := ⟨w061356 w339267, hxE⟩
  let w393202 : E := ⟨w061356 w426655, w716559⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (w651222 lE).toAffine.Nonsingular w274113 w393202 := by
    have := map_nonsingular (w651222 lE).toAffine (f := φ) Subtype.val_injective w274113 w393202
    rw [show (w651222 lE).toAffine.map φ = w651222 ℓ by ext <;> simp [w651222, v150566, φ, lE]] at this
    exact this.1 hT
  let w460184 : (w651222 lE).toAffine.Point := Point.some w274113 w393202 hE
  obtain ⟨m, hinj, w167635⟩ := w733392.C.w082847 E (LaurentSeries F) φ lE
  have w459353 : m w460184 = w740717 := by
    obtain ⟨h', e⟩ := w167635 w274113 w393202 hE
    rw [e]; rfl
  have w817707 : addOrderOf w460184 = N := by
    rw [← addOrderOf_injective m hinj w460184, w459353]; exact w472461
  have w038924 : (AddSubgroup.zmultiples w460184).map m = AddSubgroup.zmultiples w740717 := by
    rw [AddMonoidHom.map_zmultiples, w459353]; rfl
  haveI : Finite (AddSubgroup.zmultiples w460184) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, w817707 ▸ addOrderOf_nsmul_eq_zero w460184⟩).finite_zmultiples
  have w153236 : ∀ i, φ (w219778 lE (AddSubgroup.zmultiples w460184) i) = w219778 ℓ (AddSubgroup.zmultiples w740717) i := by
    intro i
    rw [← w586101 φ lE m w167635 hinj, w038924]; rfl
  have w065503 : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, w972207 w460184, w733392.V.w281531 w460184} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine w250647 w065503 w460184 N M w817707 (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, w736210, w779249, w462811⟩ := w350877 i hi
  refine ⟨G, w736210, w779249, ?_⟩
  apply φ.injective
  rw [map_zero, w124476 φ]
  have w990265 : φ ∘ ![lE, w219778 lE (AddSubgroup.zmultiples w460184) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![w311327, w072807 i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [w153236 i]; exact (w713334 i).symm
  rw [w990265, ← w124476]
  suffices hps : MvPolynomial.aeval ![w311327, w072807 i] G = 0 by rw [hps, map_zero]
  let α : w550267 ℚ →+* F := (MvPolynomial.aeval y : w550267 ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (w733392.G.w729725 (w550267 ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have w358223 : Ψ (MvPolynomial.X 0) = w311327 := by
    rw [hΨ, w326389]
    ext j
    simp only [w733392.G.w015023, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from w394524 ℚ]
    · rw [w433568, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have w313587 : Ψ (MvPolynomial.X i) = w072807 i := by
    rw [hΨ, w836823 i]
    unfold w733392.G.w015023
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [w332875]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [w733392.G.w015023, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [w462811 j, smul_zero]
  rw [w124476 Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![w311327, w072807 i] by
    funext k; fin_cases k
    · exact w358223
    · exact w313587] at hz

end

end w733392.L.w799779

namespace w733392.L

open Polynomial IntermediateField WeierstrassCurve.Affine w799779

theorem w495906 : w556393 := by
  intro F _ _ _ N M w702372 x1 w223984 h w308160 w239942 w443466 w472461 w350877
  classical
  have hU : w713127 (⊤ : ValuationSubring F) w702372 N :=
    ⟨w135425 _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), w135425 _ three_ne_zero,
      w135425 _ w308160, w135425 _ (sub_ne_zero.2 (Ne.symm w239942))⟩
  obtain ⟨⟨w231127, hDA, w443941, w105210⟩, w264725⟩ := w564601 F w702372 x1 w223984 h N ⊤ w443466 w472461 hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top w223984)
  have H := w264725 w231127 hDA w443941 w105210
  dsimp only at H
  obtain ⟨-, w326389, hT, w185635, w713334, w836823⟩ := H
  exact w977243 N M w702372 _ w350877 rfl _ _ _ _ w326389 hT w185635 w443466 w713334 w836823
