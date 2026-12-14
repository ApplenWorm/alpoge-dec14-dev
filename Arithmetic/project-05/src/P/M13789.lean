module
public import P.M02563

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core NumberField IsDedekindDomain

section Lemmas
variable {F : Type} [Field F] [NumberField F]

theorem w502113 (P : w682678 F) (r : 𝓞 F) :
    P.valuation F (algebraMap (𝓞 F) F r) < 1 ↔ r ∈ P.asIdeal := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]

theorem w261479 {P P' : w682678 F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  apply HeightOneSpectrum.ext
  ext r
  rw [← w502113, ← w502113, h]

theorem w858014 (P : w682678 F) (q : ℕ) (h : P.valuation F (q : F) < 1) :
    (q : 𝓞 F) ∈ P.asIdeal := by
  rw [← w502113, map_natCast]
  exact h

theorem w939141 (P : w682678 F) (q : ℕ) (hq : q ≠ 0) :
    P.valuation F (q : F) = WithZero.exp (-v121985 P (q : F)) := by
  unfold v121985
  rw [neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq)

theorem w602846 (P : w682678 F) (q : ℕ) (hq : q ≠ 0) : 0 ≤ v121985 P (q : F) := by
  have h1 : P.valuation F (q : F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one P _
  rw [w939141 P q hq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega

theorem w451631 (P : w682678 F) (q : ℕ) (hq : q ≠ 0) (hmem : (q : 𝓞 F) ∈ P.asIdeal) :
    1 ≤ v121985 P (q : F) := by
  have h1 : P.valuation F (q : F) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, w502113]
    exact hmem
  rw [w939141 P q hq, ← WithZero.exp_zero] at h1
  have h2 : ¬ (0 : ℤ) ≤ -v121985 P (q : F) := fun h => (not_le.mpr h1) (WithZero.exp_le_exp.mpr h)
  omega

theorem w651599 (P : w682678 F) (q : ℕ) (hq : q ≠ 0) :
    P.asIdeal ^ (v121985 P (q : F)).toNat ∣ Ideal.span {(q : 𝓞 F)} := by
  have w573381 : P.valuation F (q : F) = P.intValuation (q : 𝓞 F) := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← w573381, w939141 P q hq,
    Int.toNat_of_nonneg (w602846 P q hq)]

theorem w113320 (P : w682678 F) (q : ℕ) (hq : q.Prime) :
    P.asIdeal ^ ((v121985 P (q : F)).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  haveI : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(q : ℤ)}) P.asIdeal _
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact w651599 P q hq.ne_zero

theorem v879737 {P P' : w682678 F} (h : P ≠ P') (a b : ℕ) :
    IsCoprime (P.asIdeal ^ a) (P'.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne P.isMaximal P'.isMaximal fun h' => h (HeightOneSpectrum.ext h'))).pow

theorem w094308 {P : w682678 F} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (w681560 : (q : 𝓞 F) ∈ P.asIdeal) (w518737 : (r : 𝓞 F) ∈ P.asIdeal) : q = r := by
  by_contra w713276
  obtain ⟨u, v, huv⟩ :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hr).mpr w713276)).map (Int.castRingHom (𝓞 F))
  apply P.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left u w681560) (P.asIdeal.mul_mem_left v w518737)

theorem w907638 {y : F} (hy : y ≠ 0) : {v : w682678 F | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hunit : ∀ (v : w682678 F) (r : 𝓞 F), r ∉ v.asIdeal → v.valuation F (algebraMap (𝓞 F) F r) = 1 := by
    intro v r hr
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one v r)
      (not_lt.mp fun h => hr ((HeightOneSpectrum.intValuation_lt_one_iff_mem v r).mp h))
  refine ((Ideal.finite_factors (I := Ideal.span {a}) ?_).union
    (Ideal.finite_factors (I := Ideal.span {b}) ?_)).subset ?_
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · intro v w573381
    simp only [Set.mem_setOf_eq, Set.mem_union, Ideal.dvd_span_singleton] at w573381 ⊢
    by_contra hc
    push_neg at hc
    exact w573381 (by rw [map_div₀, hunit v a hc.1, hunit v b hc.2, div_one])

theorem w707861 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (U : Finset (w682678 F)) :
    ∑ v ∈ U, (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ∑ᶠ (v : w682678 F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hfin : {v : w682678 F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    rw [Set.setOf_or]
    exact (w907638 hx0).union (w907638 (sub_ne_zero.mpr hx1))
  rw [show (∑ᶠ (v : w682678 F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ v ∈ {v : w682678 F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal) from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => Real.log_natCast_nonneg _
  intro v w573381
  rw [Set.Finite.mem_toFinset]
  exact (Finset.mem_filter.mp w573381).2

theorem w809436 {ι : Type} (T : Finset ι) (Q : ι → w682678 F) (k : ι → ℕ)
    (hdvd : (∏ a ∈ T, (Q a).asIdeal ^ k a) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal) ≤ Real.log |(discr F : ℝ)| := by
  have hpos : ∀ a, 0 < Ideal.absNorm (Q a).asIdeal := fun a =>
    Nat.pos_of_ne_zero fun h => (Q a).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  have w728137 : (0 : ℝ) < ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun a _ => pow_pos (hpos a) _)
  calc ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal)
      = Real.log ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Nat.cast_pow, Real.log_pow]
        · intro a _
          exact_mod_cast (pow_pos (hpos a) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) := Real.log_le_log w728137 (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

def w114317 (x : F) (q : ℕ) (P : w682678 F) : ℝ :=
  if P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1 then 1 - 1 / (v121985 P (q : F) : ℝ) else 1

theorem w534898 (x : F) (q : ℕ) (P : w682678 F) (he : 1 ≤ v121985 P (q : F)) :
    w114317 x q P * (v121985 P (q : F) : ℝ) =
      (((v121985 P (q : F)).toNat - 1 : ℕ) : ℝ) +
        if P.valuation F x ≠ 1 ∨ P.valuation F (x - 1) ≠ 1 then 1 else 0 := by
  have w083233 := Int.toNat_of_nonneg (show 0 ≤ v121985 P (q : F) by omega)
  have hcast : (((v121985 P (q : F)).toNat - 1 : ℕ) : ℝ) = (v121985 P (q : F) : ℝ) - 1 := by
    have h1 : 1 ≤ (v121985 P (q : F)).toNat := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    congr 1
    exact_mod_cast w083233
  have w713276 : (v121985 P (q : F) : ℝ) ≠ 0 := by exact_mod_cast (show v121985 P (q : F) ≠ 0 by omega)
  rw [hcast, w114317]
  by_cases h : P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1
  · rw [if_pos h, if_neg (by tauto), sub_mul, one_div, inv_mul_cancel₀ w713276]
    ring
  · rw [if_neg h, if_pos (by tauto)]
    ring

end Lemmas

theorem w744171 : w193275 := by
  intro w528673 L F _ _ _ _ _ σ w x P S hw hx0 hx1 hP
  classical
  have hn : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hN : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := Nat.cast_pos.mpr Nat.card_pos
  have w141082 : ∀ (q : Nat.Primes) (g : L ≃ₐ[ℚ] L), ((q : ℕ) : 𝓞 F) ∈ (P q g).asIdeal := by
    intro q g
    apply w858014
    rw [hP q g, map_natCast σ, map_natCast g, ← map_natCast (algebraMap (𝓞 L) L),
      w502113]
    exact (hw q).2
  have step : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, w114317 x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
          Module.finrank ℚ F =
        Nat.card (L ≃ₐ[ℚ] L) * ∑ b ∈ Finset.univ.image (P q),
          w114317 x (q : ℕ) b * (v121985 b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    intro q
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_comp (fun b => w114317 x (q : ℕ) b * Real.log ((q : ℕ) : ℝ)) (P q),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hcard : (Nat.card {g : L ≃ₐ[ℚ] L //
        ∀ y : F, (P q g₀).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1} : ℝ) =
        ((Finset.univ.filter fun g => P q g = P q g₀).card : ℝ) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => P q g = P q g₀) fun g =>
          ⟨fun h => w261479 fun y => (hP q g y).trans (h y).symm,
            fun h => by rw [← h]; exact hP q g⟩),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have key := w528673 L F σ (w q) q (P q g₀) (hw q) (w141082 q g₀)
    rw [nsmul_eq_mul, ← hcard]
    linear_combination w114317 x (q : ℕ) (P q g₀) * key
  set T := S.sigma fun q => Finset.univ.image (P q) with hT
  have w920028 : ∀ a ∈ T, ((a.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by
    intro a ha
    obtain ⟨-, hb⟩ := Finset.mem_sigma.mp ha
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hb
    rw [← hg]
    exact w141082 a.1 g
  have hinj : ∀ a ∈ T, ∀ b ∈ T, a.2 = b.2 → a = b := by
    intro a ha b hb h
    have hb' : ((b.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by rw [h]; exact w920028 b hb
    exact Sigma.ext (Subtype.ext (w094308 a.1.2 b.1.2 (w920028 a ha) hb')) (heq_of_eq h)
  have hA := w809436 T (fun a => a.2) (fun a => (v121985 a.2 ((a.1 : ℕ) : F)).toNat - 1)
    (Finset.prod_dvd_of_coprime
      (fun a ha b hb hab => v879737 (fun h => hab (hinj a ha b hb h)) _ _)
      fun a _ => w113320 a.2 a.1 a.1.2)
  have hB : ∑ a ∈ T, (if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm a.2.asIdeal) else 0) ≤
      ∑ᶠ (v : w682678 F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ v ∈ T.image (fun a => a.2), (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
            Real.log (Ideal.absNorm v.asIdeal) else 0) :=
          (Finset.sum_image (s := T) (g := fun a => a.2) fun a ha b hb h => hinj a ha b hb h).symm
      _ ≤ _ := w707861 hx0 hx1 _
  have hsum : ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
      w114317 x (q : ℕ) b * (v121985 b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) ≤
      Real.log |(discr F : ℝ)| + ∑ᶠ (v : w682678 F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ a ∈ T, w114317 x (a.1 : ℕ) a.2 * (v121985 a.2 ((a.1 : ℕ) : F) : ℝ) *
            Real.log (Ideal.absNorm a.2.asIdeal) :=
          (Finset.sum_sigma S (fun q => Finset.univ.image (P q)) fun a =>
            w114317 x (a.1 : ℕ) a.2 * (v121985 a.2 ((a.1 : ℕ) : F) : ℝ) *
              Real.log (Ideal.absNorm a.2.asIdeal)).symm
      _ = ∑ a ∈ T, ((((v121985 a.2 ((a.1 : ℕ) : F)).toNat - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm a.2.asIdeal) +
            if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
              Real.log (Ideal.absNorm a.2.asIdeal) else 0) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [w534898 x _ _ (w451631 _ _ a.1.2.ne_zero (w920028 a ha))]
          split_ifs <;> ring
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add hA hB
  have w264725 : (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, w114317 x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
        Module.finrank ℚ F =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
        w114317 x (q : ℕ) b * (v121985 b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => step q
  show (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, w114317 x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) /
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≤ w351061.w647290 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
  rw [w351061.w647290, ← add_div, div_le_div_iff₀ hN hn, w264725, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le

end w439130.w966260.w930355
