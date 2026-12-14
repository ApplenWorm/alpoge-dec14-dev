module
public import P.M96168
public import P.M23781
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField

namespace w785204

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w052342 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (w573381 : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)

theorem w718093 {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

theorem w245475 {O : ValuationSubring K} (hO : w358831 k K O) {π : K} (w452736 : π ≠ 0)
    (w573381 : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have w153285 : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 w153285
  exact w052342 w452736 w573381 (hy ▸ y.2)

theorem w053754 [CharZero k] (w592256 : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : w189505 k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := w330185.v059528 w592256 t ht
  obtain ⟨c, hc⟩ := w330185.v059528 w592256 π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [w189505, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs

theorem w064434 [CharZero k] (hD : w477040) (w646408 : w867230) (w542852 : w666997)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : v607959 k K t P O) {π : K} (hπ : v022011 K O π) (s : K) :
    w716075 k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have w026012 : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : w189505 k K t π ≠ 0 := w053754 (w718093 ht hfin) ht
    (w245475 hO.1 hπ.2.1 w026012)
  have w462405 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have w452736 := hπ.2.1
  obtain ⟨hu, hu'⟩ := w542852 hD k K t P O π ht hfin hP hO hπ
  rw [w646408 hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp

end w785204

open w785204 in
theorem w632070 : w785204 := by
  intro hU hD w646408 w542852 w039027 w851760 k K _ _ _ _ t P ht hfin hP s
  rw [w851760 w039027 hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (w064434 hD w646408 w542852 ht hfin hP hO hπ s).1 hreg
  · have w462405 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, w052342 w462405 hO.2.2⟩
    exact (w064434 hD w646408 w542852 ht hfin hP hO hπ s).2 (h π hπ)

end w439130.w843312
