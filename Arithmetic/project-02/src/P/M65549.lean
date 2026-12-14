module
public import P.M26425
public import P.M09070
public import P.M06747
public import P.M34960
public import P.M27954

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry w596018

attribute [-instance] w596018.v398430

private lemma w989796 {k K : Type} [Field k] [Field K] [Algebra k K] (c : K)
    (v : Ω[K⁄k]) :
    c • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => v) =
      exteriorPower.ιMulti K 1 (fun _ : Fin 1 => c • v) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]

private lemma w951854 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (w038255 : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (1 : K) • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [w989796, w989796, smul_smul, mul_inv_cancel₀ (mul_ne_zero ht w038255)]

private lemma w443018 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (w038255 : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      t • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [w989796, w989796, smul_smul, mul_assoc, mul_inv_cancel₀ w038255, mul_one]

private lemma w058124 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (w038255 : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (-t⁻¹) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [w989796, w989796, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma w658162 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (w038255 : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      (-1 : K) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [w989796, w989796, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma w274068 : w144015 - 1 ≠ 0 := by
  intro h
  have h1 : w144015 = 1 := sub_eq_zero.mp h
  apply w758414
  change KaehlerDifferential.D ℚ w481650.K w144015 = 0
  rw [h1]
  exact Derivation.map_one_eq_zero _

private lemma w595885 {A : Type} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (w356589.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [w356589]

private lemma w144300 :
    w673851 0 = w144015 * (w144015 - 1) := by
  refine (w595885 (A := w481650.K)
    (fun i => w793116 i / w793116 0)).trans ?_
  change (1 : w481650.K) / 1 * (w144015 / 1) * (w144015 / 1 - 1 / 1) = _
  ring

private lemma w246526 :
    w673851 1 = w144015⁻¹ * (1 - w144015⁻¹) := by
  have ht : w144015 ≠ 0 := w370215
  refine (w595885 (A := w481650.K)
    (fun i => w793116 i / w793116 1)).trans ?_
  change (1 : w481650.K) / w144015 * (w144015 / w144015) *
    (w144015 / w144015 - 1 / w144015) = _
  rw [div_self ht, one_div, mul_one]

theorem w898809 : w456917 := by
  intro heq i x
  have ht : w144015 ≠ 0 := w370215
  have w038255 : w144015 - 1 ≠ 0 := w274068
  rcases w474828 x with hx | hx
  · obtain ⟨h, hI, hg⟩ := heq 0
    obtain ⟨s, hs⟩ : w078076 (X := w256029) x w097255 :=
      (w484017 x).1.1 hx
    have hs' : algebraMap (w481650.X.presheaf.stalk x) w481650.K s =
        w144015 := hs
    refine ⟨0, hx, w337898 0, hx, h, hI, ?_⟩
    have hg' : algebraMap (w481650.X.presheaf.stalk x) w481650.K
        (w481650.X.presheaf.germ (w337898 0).1 x hx h) =
        w144015 * (w144015 - 1) := (hg x hx).trans w144300
    rw [hg', pow_zero, mul_one]
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, hs']
      exact w951854 (k := ℚ) w144015 ht w038255
    · refine ⟨1, fun _ => s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hs']
      exact w443018 (k := ℚ) w144015 w038255
  · obtain ⟨h, hI, hg⟩ := heq 1
    obtain ⟨s, hs⟩ : w078076 (X := w256029) x w097255⁻¹ :=
      (w484017 x).2.1 hx
    have hs' : algebraMap (w481650.X.presheaf.stalk x) w481650.K s =
        w144015⁻¹ := hs
    refine ⟨1, hx, w337898 1, hx, h, hI, ?_⟩
    have hg' : algebraMap (w481650.X.presheaf.stalk x) w481650.K
        (w481650.X.presheaf.germ (w337898 1).1 x hx h) =
        w144015⁻¹ * (1 - w144015⁻¹) := (hg x hx).trans w246526
    rw [hg', pow_zero, mul_one]
    have hns : algebraMap (w481650.X.presheaf.stalk x) w481650.K (-s) =
        -w144015⁻¹ :=
      ((algebraMap (w481650.X.presheaf.stalk x) w481650.K).map_neg
        s).trans (congrArg Neg.neg hs')
    fin_cases i
    · refine ⟨1, fun _ => -s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hns, hs']
      exact w058124 (k := ℚ) w144015 ht w038255
    · refine ⟨1, fun _ => -1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_neg, map_one, hs']
      exact w658162 (k := ℚ) w144015 ht w038255

end w439130.V.w052580
