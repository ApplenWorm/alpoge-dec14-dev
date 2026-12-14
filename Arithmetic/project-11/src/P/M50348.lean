import P.M66992
import P.M02221
import P.M59768
import P.M64545

section

noncomputable section

namespace w403962.w759676

open NumberField IsDedekindDomain
open scoped Pointwise

section w914026

variable {L : Type} [Field L] [NumberField L]

private theorem w389472 {w : w897378 L} {q : ℕ} (hw : v367619 w q) {ι : Type} (s : Finset ι)
    (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) : w397832 w q (∏ i ∈ s, f i) = ∑ i ∈ s,
        w397832 w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w364144.w572681 L w q hw).1 1 one_ne_zero
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (w364144.w572681 L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 hs), ih hs]

variable [IsGalois ℚ L]

private theorem w551474 {w : w897378 L} {q : ℕ} (hw : v367619 w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, w397832 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  rw [← w389472 hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (w364144.w572681 L w q hw).1 _ (Algebra.norm_ne_zero_iff.2 hy)]
  simp

private theorem w532845 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp

end w914026

theorem w423590 : w914026 := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hfin (q : Nat.Primes) : ∑ᶠ g : L ≃ₐ[ℚ] L, id (w397832 (w q) q (g y)) * Real.log q =
      padicValRat q (Algebra.norm ℚ y) * Real.log (q : ℕ) := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← w551474 (hw q) hy]
    rfl
  have hinf : ∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype, ← w532845 τ hy, ← Finset.sum_neg_distrib]
    rfl
  have hsum := (w300523 hN).tsum_eq
  rw [tsum_eq_finsum (w862778 hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  rw [w039379, finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]

private theorem w226197 {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (x : X) (Y : Set X) (hY : Y.Finite) (w373938 : Y ⊆ MulAction.orbit G x) :
    Nat.card {g : G // g • x ∈ Y} = Y.ncard * Nat.card {h : G // h • x = x} := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Set.ncard_eq_toFinset_card Y hY,
    Finset.card_eq_sum_card_fiberwise (f := fun g => g • x) (t := hY.toFinset)
      (by intro g hg; simpa using hg)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨g₀, rfl⟩ := w373938 hy
  refine Finset.card_nbij' (g₀⁻¹ * ·) (g₀ * ·) ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg.2, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
    exact ⟨hy, rfl⟩

private theorem w453820 {L F : Type} [Field L] [NumberField L] [Field F]
    [NumberField F] (τ : F →+* L) (w : w897378 L) (P : w897378 F) :
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) ↔
      w.asIdeal.comap (RingOfIntegers.mapRingHom τ) = P.asIdeal := by
  refine ⟨fun h => ?_, fun h y => ?_⟩
  · ext a
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    exact (h (a : F)).symm
  · let : Algebra F L := τ.toAlgebra
    have : w.asIdeal.LiesOver P.asIdeal := ⟨h.symm⟩
    have w713276 : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    change _ ↔ w.valuation L (algebraMap F L y) < 1
    rw [← HeightOneSpectrum.valuation_liesOver L P w y]
    exact (pow_lt_one_iff_of_nonneg zero_le w713276).symm

private theorem w849841 {L F : Type} [Field L] [NumberField L] [Field F]
    [NumberField F] (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) =
      (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

private def w105953 (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero

private theorem w366856 {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime)
    (v : w897378 K) (w573381 : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (w105953 q
        hq).asIdeal := by
  refine ⟨((w105953 q hq).isPrime.isMaximal (w105953 q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rwa [w105953, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    map_natCast]

theorem w306854 : w249676 := by
  intro L F _ _ _ _ _ σ w q P ⟨hq, hqw⟩ w681560
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := w105953 q hq with w573381
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have : w.asIdeal.LiesOver v.asIdeal := w366856 q hq w hqw
  have : P.asIdeal.LiesOver v.asIdeal := w366856 q hq P w681560
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have w726689 (g : G) : g • w.asIdeal ∈ X := ⟨inferInstance, inferInstance⟩
  have w725415 : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (w453820 ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [w849841, Equiv.inv_apply]
    have := (w726689 g⁻¹).1
    exact ⟨fun h => ⟨inferInstance, ⟨h.symm⟩⟩, fun ⟨_, h⟩ => h.over.symm⟩
  have w911548 : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    exact Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have w707081 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have w637611 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have w876650 : X.ncard ≠ 0 := fun h => Nat.card_pos.ne' (by rw [← w707081, h, zero_mul])
  have w515559 : Y.ncard ≠ 0 := fun h => Nat.card_pos.ne' (by rw [← w637611, h, zero_mul])
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← w226197 w.asIdeal X (Set.finite_of_ncard_ne_zero w876650) w911548]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv w726689)).symm
  have w381300 := w226197 w.asIdeal Y (Set.finite_of_ncard_ne_zero w515559)
    (hYX.trans w911548)
  obtain ⟨Q, _, _⟩ := Set.nonempty_of_ncard_ne_zero w515559
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have w137697 : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero w876650) (by rw [← hGX, w707081])
    rw [w381300, hS, Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G,
      Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G,
      Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q),
      Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q), ← hGH, ← w637611,
      Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L),
      Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)]
    ring
  have w472461 : w481559 P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [w481559, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [w573381, w105953]
  have w035033 : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast w137697
  rw [w725415, w472461, hnorm, Real.log_pow]
  push_cast
  linear_combination Real.log q * w035033

end w403962.w759676
