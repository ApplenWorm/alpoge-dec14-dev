module
public import P.M40439
public import P.M90333
import P.M76744
import P.M22354

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma w582758 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma w302380 (c : ℕ) : ∃ (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    l.Prime ∧ A.det = l ∧ w891620 A (w130661 c) (w130661 c) := by
  by_cases hc : c = 0
  · refine ⟨3, !![1, -1; 1, 2], Nat.prime_three, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [w130661, hc, ↓reduceIte, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp <;> nlinarith [h3]
  · refine ⟨2, !![1, -1; 1, 1], Nat.prime_two, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    simp only [w130661, hc, ↓reduceIte, UpperHalfPlane.coe_I, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp

private lemma w940709 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ w012249 p) : IsIntegral ℤ y := by
  have hle : w012249 p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold w012249
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have w462571 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [w462571]
  exact hle hy

private lemma w225100 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

theorem w984049 (hT : w434199) {M : Type} [Field M]
    [NumberField M] (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (c : ℕ)
    (g : SL(2, ℤ)) (Ξ : (Fin 2 → ZMod p) → M)
    (w943557 : ∀ v, v ≠ 0 → ιM (Ξ v) = w258430 (w944130 c) p *
      w709496 (w944130 c) p v (g • w130661 c))
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U : SL(2, ℤ), U • (g • w130661 c) = g • w130661 c →
      b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := w944130 c with hk
  set τ := w130661 c with hτ
  have hpre : ∀ v : Fin 2 → ZMod p, ∃ v', (g.1.map ((↑) : ℤ → ZMod p)).mulVec v' = v := fun v =>
    ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec v, by rw [← w582758, mul_inv_cancel]; simp⟩
  obtain ⟨a', rfl⟩ := hpre a
  obtain ⟨b', rfl⟩ := hpre b
  have ha' : a' ≠ 0 := fun h => ha (by rw [h, Matrix.mulVec_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [h, Matrix.mulVec_zero])
  have hab' : ∀ U ∈ w270725 c, b' ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a' := by
    intro U hU w105713
    have hfix : (g * U * g⁻¹) • (g • τ) = g • τ := by
      rw [mul_smul, mul_smul, inv_smul_smul, (w976367 c U).2 hU]
    apply hab _ hfix
    rw [w105713]
    simp only [← w582758, inv_mul_cancel_right]
  obtain ⟨w713276, m, hm⟩ :=
    w956469 w017905 ha' hb' hab'
  have w913155 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a')) =
      w258430 k p * w709496 k p a' τ := by
    rw [w943557 _ ha, hT.w958072]
  have w934004 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b')) =
      w258430 k p * w709496 k p b' τ := by
    rw [w943557 _ hb, hT.w958072]
  obtain ⟨l, A, hl, hA, w807303⟩ := w302380 c
  have w695678 : IsIntegral ℤ (w949631 (g • τ)) := by
    rw [(hT.w084097.2 τ (g • τ)).2 ⟨g, rfl⟩ |>.symm]
    exact w406443 hT hl hA w807303
  have hint : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := by
    intro v w573381
    have hC : IsIntegral ℤ (ιM.toIntAlgHom (Ξ v)) := by
      rw [RingHom.toIntAlgHom_apply, w943557 v w573381]
      exact w108503 hT k p w695678 w573381
    exact w'.valuation_le_one (K := M)
      (⟨Ξ v, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
  have w472134 : w'.valuation M ((6 * p : ℕ) : M) = 1 := w225100 hw' dvd_rfl
  have w995993 : w'.valuation M (w258430 k p : M) = 1 := by
    rw [w258430, Nat.cast_pow, map_pow, show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul,
      map_mul, w225100 hw' (Dvd.dvd.mul_right (by norm_num) p), w472134,
      one_mul, one_pow]
  set d : M := Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b') -
    Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a') with hd
  have hμ0 : ((w258430 k p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by positivity))
  have w547309 : w709496 k p b' τ - w709496 k p a' τ ≠ 0 := sub_ne_zero.2 w713276
  have w746727 : ιM d = w258430 k p * (w709496 k p b' τ - w709496 k p a' τ) := by
    rw [hd, map_sub, w913155, w934004]
    ring
  have w579870 : d ≠ 0 := fun h => by
    have h' := w746727
    rw [h, map_zero] at h'
    exact mul_ne_zero hμ0 w547309 h'.symm
  set y : M := (w258430 k p : M) * ((6 * p : ℕ) : M) ^ m / d with hy
  have w967371 : ιM y = (6 * p : ℂ) ^ m / (w709496 k p b' τ - w709496 k p a' τ) := by
    rw [hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, w746727]
    push_cast
    field_simp
  have w110784 : IsIntegral ℤ (ιM y) := by
    have : Algebra.IsIntegral ℤ (w012249 p) := ⟨fun z =>
      (isIntegral_algHom_iff (w012249 p).subtype.toIntAlgHom Subtype.val_injective).1
        (w940709 z.2)⟩
    rw [w967371]
    exact isIntegral_trans _ hm
  have hy1 : w'.valuation M y ≤ 1 :=
    w'.valuation_le_one (K := M) (⟨y, (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 w110784⟩ : 𝓞 M)
  have hdy : d * y = (w258430 k p : M) * ((6 * p : ℕ) : M) ^ m := by
    rw [hy, mul_div_cancel₀ _ w579870]
  have w112245 : 1 ≤ w'.valuation M d := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) hdy
    rw [map_mul, map_mul, map_pow, w995993, w472134, one_pow, one_mul] at h
    exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
  have hle : w'.valuation M d ≤ 1 :=
    ((w'.valuation M).map_sub _ _).trans (max_le (hint _ hb) (hint _ ha))
  rw [Valuation.map_sub_swap]
  exact le_antisymm hle w112245

end w387988
