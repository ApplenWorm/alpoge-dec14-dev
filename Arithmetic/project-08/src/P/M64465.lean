module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness

@[expose] public section

namespace w387988

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

theorem w221323 (f : Polynomial R⟦X⟧) (φ : R⟦X⟧) :
    constantCoeff (f.eval φ) = (f.map constantCoeff).eval (constantCoeff φ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem w542901 (f : Polynomial R⟦X⟧) (hf : IsUnit f.leadingCoeff) (a : R)
    (h₀ : (f.map constantCoeff).eval a = 0)
    (h₁ : IsUnit ((f.map constantCoeff).derivative.eval a)) :
    ∃ φ : R⟦X⟧, constantCoeff φ = a ∧ f.eval φ = 0 := by
  obtain ⟨u, hu⟩ := hf
  set g : Polynomial R⟦X⟧ := Polynomial.C (↑u⁻¹ : R⟦X⟧) * f with hg
  have hgm : g.Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hmem : g.eval (C a) ∈ (Ideal.span {X} : Ideal R⟦X⟧) := by
    rw [Ideal.mem_span_singleton, X_dvd_iff, hg, Polynomial.eval_mul, Polynomial.eval_C,
      map_mul, w221323, constantCoeff_C, h₀, mul_zero]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {X} : Ideal R⟦X⟧)
      (g.derivative.eval (C a))) := by
    refine IsUnit.map _ ?_
    rw [isUnit_iff_constantCoeff, hg, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, map_mul, w221323, constantCoeff_C]
    refine IsUnit.mul ?_ (by rwa [← Polynomial.derivative_map])
    exact isUnit_iff_constantCoeff.mp u⁻¹.isUnit
  obtain ⟨φ, w432456, hsub⟩ := HenselianRing.is_henselian g hgm (C a) hmem hunit
  refine ⟨φ, ?_, ?_⟩
  · rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C, sub_eq_zero] at hsub
    exact hsub
  · have h := w432456.eq_zero
    rw [hg, Polynomial.eval_mul, Polynomial.eval_C] at h
    have h' := congrArg (fun y => (u : R⟦X⟧) * y) h
    simpa [← mul_assoc] using h'

theorem w915160 (f : Polynomial R⟦X⟧) (a : R)
    (h₁ : IsUnit ((f.map constantCoeff).derivative.eval a)) {φ ψ : R⟦X⟧}
    (hφ : constantCoeff φ = a) (hψ : constantCoeff ψ = a) (hφ₀ : f.eval φ = 0)
    (w807459 : f.eval ψ = 0) : φ = ψ := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f φ (ψ - φ)
  rw [add_sub_cancel, w807459, hφ₀, zero_add] at hk
  have hunit : IsUnit (f.derivative.eval φ + k * (ψ - φ)) := by
    rw [isUnit_iff_constantCoeff, map_add, map_mul, map_sub, hφ, hψ, sub_self, mul_zero,
      add_zero, w221323, hφ, ← Polynomial.derivative_map]
    exact h₁
  have h : (ψ - φ) * (f.derivative.eval φ + k * (ψ - φ)) = 0 := by
    rw [hk]; ring
  exact (sub_eq_zero.mp (hunit.mul_left_eq_zero.mp h)).symm

theorem w958227 (f : Polynomial R⟦X⟧) (hf : IsUnit f.leadingCoeff) (a : R)
    (h₀ : (f.map constantCoeff).eval a = 0)
    (h₁ : IsUnit ((f.map constantCoeff).derivative.eval a)) :
    ∃! φ : R⟦X⟧, constantCoeff φ = a ∧ f.eval φ = 0 := by
  obtain ⟨φ, hφ, hφ₀⟩ := w542901 f hf a h₀ h₁
  exact ⟨φ, ⟨hφ, hφ₀⟩, fun ψ ⟨hψ, w807459⟩ => w915160 f a h₁ hψ hφ w807459 hφ₀⟩

theorem w323448 (g : R →+* S) (φ : R⟦X⟧) :
    constantCoeff (PowerSeries.map g φ) = g (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

theorem w068889 (g : R →+* S) (f : Polynomial R⟦X⟧) (a : R)
    (h₁ : IsUnit ((f.map constantCoeff).derivative.eval a)) {φ : R⟦X⟧} {ψ : S⟦X⟧}
    (hφ : constantCoeff φ = a) (hφ₀ : f.eval φ = 0) (hψ : constantCoeff ψ = g a)
    (w807459 : (f.map (PowerSeries.map g)).eval ψ = 0) : PowerSeries.map g φ = ψ := by
  have hcomp : (constantCoeff : S⟦X⟧ →+* S).comp (PowerSeries.map g) =
      g.comp constantCoeff := by
    ext φ
    exact w323448 g φ
  refine w915160 (f.map (PowerSeries.map g)) (g a) ?_ ?_ hψ ?_ w807459
  · have h := h₁.map g
    rw [← Polynomial.eval_map_apply] at h
    rwa [Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.derivative_map]
  · rw [w323448, hφ]
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom, hφ₀, map_zero]

theorem w045577 (φ : R⟦X⟧) (n : ℕ) : (X : R⟦X⟧) ^ n ∣ φ - (trunc n φ : R⟦X⟧) := by
  rw [X_pow_dvd_iff]
  intro m hm
  simp [coeff_trunc, hm]

theorem w014260 [IsLocalRing R] (Q : Polynomial (Polynomial R)) {t₀ : R}
    (ht : t₀ ∈ IsLocalRing.maximalIdeal R) (z : R) :
    IsLocalRing.residue R ((Q.map (Polynomial.evalRingHom t₀)).eval z) =
      IsLocalRing.residue R ((Q.map (Polynomial.evalRingHom 0)).eval z) := by
  have hcomp : (IsLocalRing.residue R).comp (Polynomial.evalRingHom t₀) =
      (IsLocalRing.residue R).comp (Polynomial.evalRingHom 0) := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · simpa [IsLocalRing.residue_eq_zero_iff] using ht
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hcomp]

theorem w912647 [IsLocalRing R] (H : Polynomial R) {y a : R}
    (h : y - a ∈ IsLocalRing.maximalIdeal R) :
    IsLocalRing.residue R (H.eval y) = IsLocalRing.residue R (H.eval a) := by
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub y a H
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hq]
  exact Ideal.mul_mem_right q _ h

theorem w724571 [IsLocalRing R] (f : Polynomial (Polynomial R)) (a : R)
    (h₁ : IsUnit ((f.map (Polynomial.evalRingHom 0)).derivative.eval a)) {φ : R⟦X⟧}
    (hφ : constantCoeff φ = a)
    (hφ₀ : (f.map (Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* R⟦X⟧)).eval φ = 0)
    {t₀ x : R} (ht : t₀ ∈ IsLocalRing.maximalIdeal R) (hx : x - a ∈ IsLocalRing.maximalIdeal R)
    (hx₀ : (f.map (Polynomial.evalRingHom t₀)).eval x = 0) (n : ℕ) :
    t₀ ^ n ∣ x - (trunc n φ).eval t₀ := by
  rcases n with _ | n
  · simp
  set P := trunc (n + 1) φ with hP
  set y := P.eval t₀ with hy
  set c : Polynomial R →+* R⟦X⟧ := Polynomial.coeToPowerSeries.ringHom with hc
  have h2 : (X : R⟦X⟧) ^ (n + 1) ∣ c (f.eval P) := by
    have hd := Polynomial.sub_dvd_eval_sub φ (c P) (f.map c)
    rw [hφ₀, zero_sub, Polynomial.eval_map, Polynomial.eval₂_hom] at hd
    exact dvd_neg.mp ((w045577 φ (n + 1)).trans hd)
  have h3 : (Polynomial.X : Polynomial R) ^ (n + 1) ∣ f.eval P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have h2' := X_pow_dvd_iff.mp h2 d hd
    rwa [hc, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at h2'
  set G := f.map (Polynomial.evalRingHom t₀) with hG
  have h4 : t₀ ^ (n + 1) ∣ G.eval y := by
    have e : G.eval y = (f.eval P).eval t₀ := by
      rw [hG, Polynomial.eval_map]
      exact Polynomial.eval₂_hom (Polynomial.evalRingHom t₀) P
    rw [e]
    obtain ⟨q, hq⟩ := h3
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact dvd_mul_right _ _
  have hya : y - a ∈ IsLocalRing.maximalIdeal R := by
    have hP0 : P.eval 0 = a := by
      simp [← Polynomial.coeff_zero_eq_eval_zero, hP, coeff_trunc, hφ]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub t₀ 0 P
    rw [hP0, sub_zero] at hq
    rw [hy, hq]
    exact Ideal.mul_mem_right q _ ht
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion G y (x - y)
  rw [add_sub_cancel, hx₀] at hk
  have hU : IsUnit (G.derivative.eval y + k * (x - y)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    have hxy : x - y ∈ IsLocalRing.maximalIdeal R := by
      have := Ideal.sub_mem _ hx hya
      rwa [sub_sub_sub_cancel_right] at this
    rw [map_add, map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr hxy, mul_zero, add_zero, hG,
      Polynomial.derivative_map, w014260 _ ht,
      w912647 _ hya, ← Polynomial.derivative_map]
    exact (h₁.map (IsLocalRing.residue R)).ne_zero
  have hmul : (x - y) * (G.derivative.eval y + k * (x - y)) = -G.eval y := by
    linear_combination -hk
  obtain ⟨v, w573381⟩ := hU
  have hxy : x - y = -G.eval y * ↑v⁻¹ := by
    rw [← hmul, ← w573381, mul_assoc, Units.mul_inv, mul_one]
  rw [hxy]
  exact (dvd_neg.mpr h4).mul_right _

theorem w479057 :
    (constantCoeff : R⟦X⟧ →+* R).comp
        (Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* R⟦X⟧) =
      Polynomial.evalRingHom 0 := by
  refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp

theorem w704922 [IsLocalRing R] (f : Polynomial (Polynomial R))
    (hf : IsUnit (f.leadingCoeff.eval 0)) (a : R)
    (h₀ : (f.map (Polynomial.evalRingHom 0)).eval a = 0)
    (h₁ : IsUnit ((f.map (Polynomial.evalRingHom 0)).derivative.eval a)) :
    ∃ φ : R⟦X⟧, constantCoeff φ = a ∧
      (f.map (Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* R⟦X⟧)).eval φ = 0 ∧
      ∀ t₀ x : R, t₀ ∈ IsLocalRing.maximalIdeal R → x - a ∈ IsLocalRing.maximalIdeal R →
        (f.map (Polynomial.evalRingHom t₀)).eval x = 0 → ∀ n : ℕ,
          t₀ ^ n ∣ x - (trunc n φ).eval t₀ := by
  set c : Polynomial R →+* R⟦X⟧ := Polynomial.coeToPowerSeries.ringHom with hc
  have w428092 : (f.map c).map constantCoeff = f.map (Polynomial.evalRingHom 0) := by
    rw [Polynomial.map_map, hc, w479057]
  have hlead : IsUnit (f.map c).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (Polynomial.coe_injective R), hc,
      Polynomial.coeToPowerSeries.ringHom_apply, isUnit_iff_constantCoeff]
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hf
  obtain ⟨φ, hφ, hφ₀⟩ := w542901 (f.map c) hlead a (by rwa [w428092])
    (by rwa [w428092])
  exact ⟨φ, hφ, hφ₀, fun t₀ x ht hx hx₀ n =>
    w724571 f a h₁ hφ hφ₀ ht hx hx₀ n⟩

end w387988
