import P.M15312
import P.M89549

namespace w823596

open NumberField IsDedekindDomain Module Real

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

omit [NumberField F] in
theorem w059386 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 E) | w.under (𝓞 F) ∈ S}.Finite := by
  refine (Ideal.finite_factors (I := (∏ v ∈ S, v.asIdeal).map (algebraMap (𝓞 F) (𝓞 E))) ?_).subset fun w m => ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  · have : (w.under (𝓞 F)).asIdeal ∣ ∏ v ∈ S, v.asIdeal :=
      Finset.dvd_prod_of_mem (a := w.under (𝓞 F)) HeightOneSpectrum.asIdeal m
    exact Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 (Ideal.le_of_dvd this))

theorem w046008 {n : ℕ} (hn : finrank ℚ E ≤ n) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∉ S → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    differentIdeal (𝓞 F) (𝓞 E) ∣ (∏ w ∈ (w059386 (E := E) S).toFinset,
      w.asIdeal ^ (w.asIdeal.ramificationIdx (𝓞 F) - 1)) *
        Ideal.span {(n.factorial : 𝓞 E)} ^ (n ^ n * n) ^ (2 * (n ^ n) ^ 2) := by
  refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot).2 fun P hP =>
    emultiplicity_le_emultiplicity_iff.2 fun k hk => ?_
  let w : HeightOneSpectrum (𝓞 E) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
  have := w.isMaximal
  obtain ⟨p, j, hj, m, hp, e⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  rcases le_or_gt p n with l | l
  · have := Fact.mk hp
    have h1 : p ^ k ∣ (discr E).natAbs := by
      rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E)]
      refine ((pow_dvd_pow_of_dvd (e ▸ dvd_pow_self p hj.ne' : p ∣ Ideal.absNorm P) k).trans ?_).mul_right _
      rw [← map_pow]
      exact map_dvd _ hk
    have h2 := (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization
      (Int.natAbs_ne_zero.2 (discr_ne_zero E))).1 h1)).trans (w711555.w908097 hn l)
    refine ((pow_dvd_pow_of_dvd (Ideal.dvd_span_singleton.2 ?_) k).trans
      (pow_dvd_pow _ ((Nat.lt_pow_self hp.one_lt).le.trans h2))).mul_left _
    obtain ⟨r, hr⟩ := Nat.dvd_factorial hp.pos l
    rw [hr, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ m
  · have h1 : finrank F E ≤ n := le_trans
      (finrank_mul_finrank ℚ F E ▸ Nat.le_mul_of_pos_left _ finrank_pos) hn
    have h2 : k < w.asIdeal.ramificationIdx (𝓞 F) := not_le.1 fun o =>
      w780286 w hp m (h1.trans_lt l) ((pow_dvd_pow _ o).trans hk)
    by_cases o : w.under (𝓞 F) ∈ S
    · exact ((pow_dvd_pow P (Nat.le_sub_one_of_lt h2)).trans (Finset.dvd_prod_of_mem
        (fun w : HeightOneSpectrum (𝓞 E) => w.asIdeal ^ (w.asIdeal.ramificationIdx (𝓞 F) - 1))
          ((w059386 S).mem_toFinset.2 o))).mul_right _
    · rw [h w o, Nat.lt_one_iff] at h2
      rw [h2, pow_zero]
      exact one_dvd _

end

theorem w088748 : ∃ Φ, v692636 Φ ∧ ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), finrank ℚ E ≤ n →
    (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∉ S → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
      v341924 E ≤ finrank F E * v341924 F + (finrank F E - 1) * ∑ v ∈ S, w900349 v + Φ n := by
  obtain ⟨Φ, a, b⟩ := w177381 (Φ := fun n => (n ^ n * n) ^ (2 * (n ^ n) ^ 2) * (n * n.factorial)) (by fun_prop)
  refine ⟨Φ, a, fun F E _ _ _ _ _ n S hn h => ?_⟩
  have N (w : HeightOneSpectrum (𝓞 E)) : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot
  have h1 := map_dvd Ideal.absNorm (w046008 hn h)
  simp only [map_mul, map_prod, map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h1
  have p := Finset.prod_ne_zero_iff.2 fun w (_ : w ∈ (w059386 (E := E) S).toFinset) =>
    pow_ne_zero (w.asIdeal.ramificationIdx (𝓞 F) - 1) (N w)
  have f := n.factorial_pos
  have h2 := log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot)))
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) h1))
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 p) (by positivity), Nat.cast_prod,
    log_prod fun w _ => Nat.cast_ne_zero.2 (pow_ne_zero _ (N w)), Nat.cast_pow, log_pow, Nat.cast_pow n.factorial,
    log_pow] at h2
  obtain ⟨s₁, -, s₂, -⟩ := w309477 S (w059386 (E := E) S).toFinset fun w => (w059386 S).mem_toFinset
  have h3 : ∑ w ∈ (w059386 (E := E) S).toFinset,
      log ((Ideal.absNorm w.asIdeal ^ (w.asIdeal.ramificationIdx (𝓞 F) - 1) : ℕ) : ℝ) =
        ∑ w ∈ (w059386 (E := E) S).toFinset, w.asIdeal.ramificationIdx (𝓞 F) * w900349 w -
          ∑ w ∈ (w059386 (E := E) S).toFinset, w900349 w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Nat.cast_pow, log_pow, Nat.cast_pred (Ideal.ramificationIdx_pos _ _), sub_one_mul, w900349]
  have h4 : (((n ^ n * n) ^ (2 * (n ^ n) ^ 2) : ℕ) : ℝ) * (finrank ℚ E * log n.factorial) ≤ Φ n :=
    le_trans (by
      rw [Nat.cast_mul _ (n * _), Nat.cast_mul n]
      gcongr
      exact log_le_self (Nat.cast_nonneg _)) (Nat.cast_le.2 (b n n le_rfl))
  rw [w090184 (F := F)]
  linarith

end w823596
