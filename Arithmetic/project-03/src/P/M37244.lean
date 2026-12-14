module
public import P.M13879
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

noncomputable section

namespace w439130.w611278

open Polynomial NumberField Module

private lemma w031497 {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {g : R[X]} (hg : g.Monic) {θ : A} (hθ : aeval θ g = 0) {n : ℕ}
    (hn : g.natDegree = n) (hn1 : 1 ≤ n) (p : R[X]) :
    aeval θ p = ∑ k : Fin n, algebraMap R A ((p %ₘ g).coeff k) * θ ^ (k : ℕ) := by
  have hg1 : g ≠ 1 := by
    rintro rfl
    simp at hn
    omega
  have w795580 : (p %ₘ g).natDegree < n := hn ▸ natDegree_modByMonic_lt p hg hg1
  rw [← aeval_modByMonic_eq_self_of_root hθ, aeval_eq_sum_range' w795580,
    ← Fin.sum_univ_eq_sum_range (fun k => (p %ₘ g).coeff k • θ ^ k)]
  simp [Algebra.smul_def]

private lemma w232303 {L : Type*} [Field L] [NumberField L] {θ : L}
    (h : IntermediateField.adjoin ℚ {θ} = ⊤) : (minpoly ℚ θ).natDegree = finrank ℚ L := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ)]
  exact (IntermediateField.equivOfEq h).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_top')

private lemma w298428 {L : Type*} [Field L] [NumberField L] {θ : L}
    (h : IntermediateField.adjoin ℚ {θ} = ⊤) (α : L) : ∃ p : ℚ[X], aeval θ p = α := by
  have hα : α ∈ (IntermediateField.adjoin ℚ {θ}).toSubalgebra := by
    rw [h]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic θ), Algebra.adjoin_singleton_eq_range_aeval] at hα
  obtain ⟨p, rfl⟩ := hα
  exact ⟨p, rfl⟩

private lemma w077507 {L : Type*} [Field L] [NumberField L] {θ : L}
    (h : IntermediateField.adjoin ℚ {θ} = ⊤) (α : L) :
    ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) := by
  obtain ⟨p, rfl⟩ := w298428 h α
  refine ⟨fun k => (p %ₘ minpoly ℚ θ).coeff k, ?_⟩
  rw [w031497 (minpoly.monic (Algebra.IsIntegral.isIntegral θ))
    (minpoly.aeval ℚ θ) (w232303 h) finrank_pos]
  simp

private lemma w505847 {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  rw [Finset.prod_eq_multiset_prod, prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]
  rfl

private lemma w691781 {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ)
    {D : ℝ} (hD : 0 ≤ D) {d : ℕ} (hs : s.card ≤ d) (hsize : ∀ i ∈ s, ‖v i‖ ≤ Real.exp D)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Real.exp (-D) ≤ ‖v i - v j‖) {i : ι} (hi : i ∈ s) (k : ℕ) :
    ‖(Lagrange.basis s v i).coeff k‖ ≤ 2 ^ d * Real.exp (2 * D * d) := by
  have hinj : Set.InjOn v s := by
    intro a ha b hb hab
    by_contra w713276
    have := hsep a ha b hb w713276
    rw [hab, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  have hmeas : (Lagrange.basis s v i).mahlerMeasure ≤ Real.exp (2 * D * d) := by
    rw [Lagrange.basis, w505847]
    have hfac : ∀ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).mahlerMeasure ≤
        Real.exp (2 * D) := by
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      have hjs := Finset.mem_of_mem_erase hj
      rw [Lagrange.basisDivisor, mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_X_sub_C,
        norm_inv, show 2 * D = D + D by ring, Real.exp_add]
      have h1 : ‖v i - v j‖⁻¹ ≤ Real.exp D := by
        have hpos : 0 < ‖v i - v j‖ := lt_of_lt_of_le (Real.exp_pos _) (hsep i hi j hjs hji.symm)
        rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
        exact hsep i hi j hjs hji.symm
      have h2 : max 1 ‖v j‖ ≤ Real.exp D := max_le (Real.one_le_exp hD) (hsize j hjs)
      exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    calc ∏ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).mahlerMeasure
        ≤ ∏ _j ∈ s.erase i, Real.exp (2 * D) :=
          Finset.prod_le_prod₀ (fun _ _ => mahlerMeasure_nonneg _) hfac
      _ = Real.exp (2 * D) ^ (s.erase i).card := Finset.prod_const _
      _ ≤ Real.exp (2 * D) ^ d :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity))
            ((Finset.card_erase_le).trans hs)
      _ = Real.exp (2 * D * d) := by rw [← Real.exp_nat_mul]; ring_nf
  have w795580 : (Lagrange.basis s v i).natDegree ≤ d := by
    rw [Lagrange.natDegree_basis hinj hi]
    omega
  calc ‖(Lagrange.basis s v i).coeff k‖
      ≤ ((Lagrange.basis s v i).natDegree.choose k : ℝ) * (Lagrange.basis s v i).mahlerMeasure :=
        norm_coeff_le_choose_mul_mahlerMeasure k _
    _ ≤ 2 ^ d * Real.exp (2 * D * d) := by
        gcongr
        · exact (mahlerMeasure_nonneg _)
        · calc ((Lagrange.basis s v i).natDegree.choose k : ℝ)
              ≤ 2 ^ (Lagrange.basis s v i).natDegree := by exact_mod_cast Nat.choose_le_two_pow _ _
            _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) w795580

private lemma w096735 {L : Type*} [Field L] [NumberField L] {d : ℕ}
    (hd : finrank ℚ L ≤ d) {θ : L} {D : ℝ} (hD : 0 ≤ D)
    (hsize : ∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp D)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-D) ≤ ‖φ θ - ψ θ‖) {α : L} {B : ℝ}
    (hα : ∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) (c : Fin (finrank ℚ L) → ℚ)
    (hc : α = ∑ k, (c k : L) * θ ^ (k : ℕ)) (k : Fin (finrank ℚ L)) :
    |(c k : ℝ)| ≤ (d + 1) * 2 ^ d * Real.exp (2 * D * d) * Real.exp B := by
  classical
  set s : Finset (L →+* ℂ) := Finset.univ with hs
  set v : (L →+* ℂ) → ℂ := fun φ => φ θ with w573381
  set P : ℂ[X] := ∑ j : Fin (finrank ℚ L), C ((c j : ℚ) : ℂ) * X ^ (j : ℕ) with hP
  have hcard : s.card = finrank ℚ L := by
    rw [hs, Finset.card_univ, NumberField.Embeddings.card]
  have hinj : Set.InjOn v s := by
    intro φ _ ψ _ h
    by_contra w713276
    have := hsep φ ψ w713276
    simp only [w573381] at h
    rw [h, sub_self, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  have heval : ∀ φ : L →+* ℂ, P.eval (v φ) = φ α := by
    intro φ
    simp [hP, w573381, hc, eval_finsetSum, map_sum]
  have w534171 := Lagrange.eq_interpolate hinj (f := P)
    (by rw [hcard]; exact degree_sum_fin_lt _)
  have hcoeff : ((c k : ℚ) : ℂ) = ∑ φ ∈ s, φ α * (Lagrange.basis s v φ).coeff k := by
    have h1 : P.coeff k = (c k : ℂ) := by
      simp [hP, Fin.val_inj]
    rw [← h1, w534171]
    simp [Lagrange.interpolate_apply, coeff_C_mul, heval]
  have w220495 : ∀ φ ∈ s, ‖φ α * (Lagrange.basis s v φ).coeff k‖ ≤
      Real.exp B * (2 ^ d * Real.exp (2 * D * d)) := by
    intro φ hφ
    rw [norm_mul]
    exact mul_le_mul (hα φ)
      (w691781 s v hD (by rw [hcard]; exact hd) (fun ψ _ => hsize ψ)
        (fun φ _ ψ _ h => hsep φ ψ h) hφ k) (norm_nonneg _) (Real.exp_pos _).le
  rw [← Complex.norm_ratCast, hcoeff]
  calc ‖∑ φ ∈ s, φ α * (Lagrange.basis s v φ).coeff k‖
      ≤ ∑ φ ∈ s, ‖φ α * (Lagrange.basis s v φ).coeff k‖ := norm_sum_le _ _
    _ ≤ s.card • (Real.exp B * (2 ^ d * Real.exp (2 * D * d))) :=
        Finset.sum_le_card_nsmul _ _ _ w220495
    _ = (s.card : ℝ) * (2 ^ d * Real.exp (2 * D * d) * Real.exp B) := by
        rw [nsmul_eq_mul]; ring
    _ ≤ (d + 1) * (2 ^ d * Real.exp (2 * D * d) * Real.exp B) := by
        gcongr
        have : s.card ≤ d := by rw [hcard]; exact hd
        exact_mod_cast this.trans (Nat.le_succ d)
    _ = (d + 1) * 2 ^ d * Real.exp (2 * D * d) * Real.exp B := by ring

private lemma w294895 (d : ℕ) (C₁ : ℝ) (L : Type*) [Field L] [NumberField L]
    (hd : finrank ℚ L ≤ d) (θ : L) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hsize : ∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp C₁)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C₁) ≤ ‖φ θ - ψ θ‖) (α : L) (B : ℝ)
    (hα : ∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) :
    ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
      ∀ k, |(c k : ℝ)| ≤ Real.exp (B + (Real.log ((d + 1) * 2 ^ d) + 2 * max C₁ 0 * d)) := by
  obtain ⟨c, hc⟩ := w077507 hθ α
  refine ⟨c, hc, fun k => ?_⟩
  have hD : 0 ≤ max C₁ 0 := le_max_right _ _
  have hsize' : ∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp (max C₁ 0) :=
    fun φ => (hsize φ).trans (Real.exp_le_exp.mpr (le_max_left _ _))
  have w974988 : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-max C₁ 0) ≤ ‖φ θ - ψ θ‖ :=
    fun φ ψ h => (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))).trans (hsep φ ψ h)
  refine (w096735 hd hD hsize' w974988 hα c hc k).trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  ring

private lemma w376574 {L : Type*} [Field L] [NumberField L] (θ : 𝓞 L)
    (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤) :
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 := by
  have hint : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  let pb : PowerBasis ℚ L := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (θ : L) := by simp [pb]
  set r : ℚ := Algebra.discr ℚ pb.basis with hr
  have hr0 : r ≠ 0 := Algebra.discr_not_zero_of_basis ℚ pb.basis
  have hmem : ∀ x : 𝓞 L, r.num • x ∈ Algebra.adjoin ℤ {θ} := by
    intro x
    have h1 : r • (x : L) ∈ Algebra.adjoin ℤ {pb.gen} :=
      Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ)
        (hgen ▸ RingOfIntegers.isIntegral_coe θ) (RingOfIntegers.isIntegral_coe x)
    have h2 : ((r.num • x : 𝓞 L) : L) ∈ Algebra.adjoin ℤ {(θ : L)} := by
      have : ((r.num • x : 𝓞 L) : L) = (r.den : ℤ) • (r • (x : L)) := by
        rw [← smul_assoc]
        push_cast
        rw [show ((r.den : ℤ) • r : ℚ) = (r.num : ℚ) by
          rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]; exact Rat.mul_den_eq_num r]
        simp [Algebra.smul_def]
      rw [this]
      exact Subalgebra.smul_mem _ (hgen ▸ h1) _
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h2 ⊢
    obtain ⟨p, hp⟩ := h2
    refine ⟨p, RingOfIntegers.coe_injective ?_⟩
    change (algebraMap (𝓞 L) L) (aeval θ p) = _
    rw [← Polynomial.aeval_algebraMap_apply]
    exact hp
  set I : Ideal (𝓞 L) := Ideal.span {((r.num : ℤ) : 𝓞 L)}
  have hI : I.toAddSubgroup ≤ (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have := hmem x
    rw [zsmul_eq_mul, mul_comm] at this
    exact this
  have hI0 : I.toAddSubgroup.index ≠ 0 := by
    have : Ideal.absNorm I ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact_mod_cast Rat.num_ne_zero.mpr hr0
    exact this
  intro h0
  exact hI0 (Nat.eq_zero_of_zero_dvd (h0 ▸ AddSubgroup.index_dvd_of_le hI))

private lemma w967564 {L : Type*} [Field L] [NumberField L]
    (q : Nat.Primes) (α : L)
    (hα : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      w.valuation L α ≤ 1) :
    ∃ b : ℕ, ¬ (q : ℕ) ∣ b ∧ ∃ y : 𝓞 L, (y : L) = b * α := by
  obtain ⟨⟨N, hN⟩, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) (Rₘ := ℚ) α (Algebra.IsIntegral.isIntegral α)
  have w595136 : N ≠ 0 := nonZeroDivisors.ne_zero hN
  have w355346 : IsIntegral ℤ ((N.natAbs : L) * α) := by
    have h : IsIntegral ℤ ((N : L) * α) := by
      simpa [Submonoid.smul_def, zsmul_eq_mul] using hint
    rcases Int.natAbs_eq N with hN' | hN'
    · rw [hN'] at h
      simpa using h
    · rw [hN'] at h
      simpa using h.neg
  obtain ⟨e, b, hb, w285842⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr w595136)
    (q : ℕ) q.prop.ne_one
  refine ⟨b, hb, ?_⟩
  suffices w107972 : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      w.valuation L ((b : L) * α) ≤ 1 by
    obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := 𝓞 L) (K := L) ((b : L) * α) w107972
    exact ⟨y, hy⟩
  intro w
  by_cases hq : ((q : ℕ) : 𝓞 L) ∈ w.asIdeal
  · rw [map_mul]
    have hb1 : w.valuation L (b : L) ≤ 1 := by
      simpa using w.valuation_le_one (K := L) (b : 𝓞 L)
    exact mul_le_one' hb1 (hα w hq)
  · have w094685 : w.valuation L ((q : ℕ) : L) = 1 := by
      simpa using (w.valuation_eq_one_iff_notMem (K := L)).mpr hq
    have hM : w.valuation L ((N.natAbs : L) * α) ≤ 1 := by
      simpa using w.valuation_le_one (K := L) (⟨_, w355346⟩ : 𝓞 L)
    rw [w285842, Nat.cast_mul, Nat.cast_pow, mul_assoc, map_mul, map_pow, w094685, one_pow,
      one_mul] at hM
    exact hM

private lemma w229731 {L : Type*} [Field L] [NumberField L] (θ : 𝓞 L)
    (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤) (q : Nat.Primes) (α : L)
    (hα : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      w.valuation L α ≤ 1) :
    ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * (θ : L) ^ (k : ℕ) ∧
      ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
        (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤
          padicValRat (q : ℕ) (c k) := by
  have : Fact (q : ℕ).Prime := ⟨q.prop⟩
  set m := (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index with hm
  have hm0 : m ≠ 0 := w376574 θ hθ
  obtain ⟨b, hb, y, hy⟩ := w967564 q α hα
  have w055743 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero _)
  have hmem : m • y ∈ Algebra.adjoin ℤ {θ} :=
    AddSubgroup.nsmul_index_mem (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup y
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hpL : aeval (θ : L) p = (m : L) * b * α := by
    have : aeval (θ : L) p = ((m • y : 𝓞 L) : L) := by
      change aeval (algebraMap (𝓞 L) L θ) p = _
      rw [Polynomial.aeval_algebraMap_apply]
      exact congrArg _ hp
    rw [this, mul_assoc, ← hy, nsmul_eq_mul]
    simp
  have w805253 : IsIntegral ℤ (θ : L) := RingOfIntegers.isIntegral_coe θ
  have w795580 : (minpoly ℤ (θ : L)).natDegree = finrank ℚ L := by
    rw [← w232303 hθ,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ w805253,
      (minpoly.monic w805253).natDegree_map]
  rw [w031497 (minpoly.monic w805253) (minpoly.aeval ℤ _) w795580 finrank_pos]
    at hpL
  obtain ⟨a, ha⟩ : ∃ a : Fin (finrank ℚ L) → ℤ,
      ∑ k, (a k : L) * (θ : L) ^ (k : ℕ) = (m : L) * b * α :=
    ⟨fun k => (p %ₘ minpoly ℤ (θ : L)).coeff k, by simpa using hpL⟩
  have w710219 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  have w959584 : (b : ℚ) ≠ 0 := by exact_mod_cast w055743
  refine ⟨fun k => (a k : ℚ) / ((m : ℚ) * b), ?_, ?_⟩
  · have hmb : ((m : L) * b) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hm0) (Nat.cast_ne_zero.mpr w055743)
    have hsum : ∑ k, (((a k : ℚ) / ((m : ℚ) * b) : ℚ) : L) * (θ : L) ^ (k : ℕ) =
        ((m : L) * b)⁻¹ * ∑ k, (a k : L) * (θ : L) ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hsum, ha]
    field_simp
  · intro k hk
    have hak : (a k : ℚ) ≠ 0 := by
      intro h
      apply hk
      simp [h]
    rw [padicValRat.div hak (mul_ne_zero w710219 w959584), padicValRat.mul w710219 w959584, padicValRat.of_int,
      padicValRat.of_nat, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hb]
    have h0 : (0 : ℤ) ≤ (padicValInt (q : ℕ) (a k) : ℤ) := Nat.cast_nonneg _
    push_cast
    omega

public theorem w376103 : w469476 := by
  intro d C₁
  refine ⟨Real.log ((d + 1) * 2 ^ d) + 2 * max C₁ 0 * d, fun L _ _ hd => ⟨?_, ?_⟩⟩
  · intro θ hθ hsize hsep α B hα
    exact w294895 d C₁ L hd θ hθ hsize hsep α B hα
  · intro θ hθ q α hα
    exact w229731 θ hθ q α hα

end w439130.w611278
