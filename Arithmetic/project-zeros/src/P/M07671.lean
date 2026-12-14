import Mathlib
import P.M33870
import P.M90366
import P.M35599
import P.M23285
import P.M64436
import P.M62525
import P.M27301

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private lemma w957102 {L : Type} [Field L] [NumberField L]
    (c : w043154 L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.v471415 n / (Real.log n : ℂ)) s := by
  have h := w043154.w315403 c hs
  unfold LSeriesSummable at *
  have w308160 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded
    (g := fun n ↦ ‖LSeries.term c.v471415 s n‖ / Real.log 2)
    ((summable_norm_iff.mpr h).div_const _) ?_
  intro n
  rcases n with _ | _ | n
  · simp [LSeries.term_def]
  · simp [LSeries.term_def]
    positivity
  · have hn : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hl : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hn
    rw [LSeries.term_def, LSeries.term_def, if_neg (by omega), if_neg (by omega), div_right_comm,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le w308160 hl)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) w308160 hl

open scoped Classical in
private lemma w249237 (hm : m ≠ ⊥) [Finite (w471688 K M m)]
    [Fintype (w471688 K M m →* ℂˣ)] (n : ℕ) :
    (Nat.card (w471688 K M m) : ℝ) *
        ({v ∈ w922367 K M m | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) ≤
      (∑ χ : w471688 K M m →* ℂˣ, (w928857 hm χ).v471415 n / (Real.log n : ℂ)).re := by
  set h : ℝ := (Nat.card (w471688 K M m) : ℝ) with hh
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  rw [← Finset.sum_div, ← finsum_eq_sum_of_fintype, w552024 hm n]
  set G : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        w139705 K M m (v.asIdeal ^ k) ⊤ then h * Real.log (Ideal.absNorm v.asIdeal) else 0
    with w281082
  have hG : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        w139705 K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (w471688 K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        ((G v : ℝ) : ℂ) := by
    intro v
    simp only [w281082, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [hh]
  rw [finsum_congr hG]
  have w310810 : ∀ v, 0 ≤ G v := fun v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
    · exact le_rfl
  have w183632 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 0 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hne1 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 1 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  rcases lt_or_ge n 2 with hn | hn
  · have w181343 : {v ∈ w922367 K M m | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ w573381
      have := w183632 v
      have := hne1 v
      omega
    have w463900 : Real.log (n : ℝ) = 0 := by
      interval_cases n <;> simp
    rw [w181343, Set.ncard_empty, w463900]
    simp
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage fun a _ b _ hab ↦
      IsDedekindDomain.HeightOneSpectrum.ext hab
  set T := hfin.toFinset with hT
  have hsupp : Function.support (fun v ↦ ((G v : ℝ) : ℂ)) ⊆ (T : Set _) := by
    intro v w573381
    rw [Function.mem_support] at w573381
    rw [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra w865778
    apply w573381
    rw [Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ if_neg ?_
    rintro ⟨h1, -⟩
    apply w865778
    rw [← h1]
    exact Nat.le_self_pow (by rw [Finset.mem_Icc] at hk; omega) _
  have w083048 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Complex.ofReal_sum, ← Complex.ofReal_div,
    Complex.ofReal_re, le_div_iff₀ w083048]
  set P := T.filter (fun v ↦ v ∈ w922367 K M m ∧ Ideal.absNorm v.asIdeal = n) with hP
  have w131731 : {v ∈ w922367 K M m | Ideal.absNorm v.asIdeal = n} = (P : Set _) := by
    ext v
    simp only [hP, hT, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.le, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [w131731, Set.ncard_coe_finset]
  calc h * (P.card : ℝ) * Real.log n = ∑ _v ∈ P, h * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ P, G v := by
        refine Finset.sum_le_sum fun v w573381 ↦ ?_
        rw [hP, Finset.mem_filter] at w573381
        obtain ⟨-, ⟨hv1, w291978⟩, w677075⟩ := w573381
        have hk : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ if Ideal.absNorm v.asIdeal ^ k = n ∧
          IsCoprime v.asIdeal m ∧ w139705 K M m (v.asIdeal ^ k) ⊤ then
            h * Real.log (Ideal.absNorm v.asIdeal) else 0) (fun k _ ↦ ?_) hk)
        · simp only [pow_one]
          rw [if_pos ⟨w677075, hv1, w291978⟩, w677075]
        · split_ifs
          · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
          · exact le_rfl
    _ ≤ ∑ v ∈ T, G v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦ w310810 v

theorem w779798 (hm : m ≠ ⊥) [Finite (w471688 K M m)] (s : ℝ) (hs : 1 < s) :
    (Nat.card (w471688 K M m) : ℝ) * (w922367 K M m).primeIdealZetaSum s ≤
      ∑ᶠ χ : w471688 K M m →* ℂˣ, Real.log ‖(w928857 hm χ).w040367 s‖ := by
  have := w590937 K M m
  have : Finite (w471688 K M m →* ℂˣ) := w828331
  let := Fintype.ofFinite (w471688 K M m →* ℂˣ)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have w463900 : ∀ χ : w471688 K M m →* ℂˣ, Real.log ‖(w928857 hm χ).w040367 s‖ =
      (LSeries (fun n ↦ (w928857 hm χ).v471415 n / (Real.log n : ℂ)) s).re := by
    intro χ
    rw [w043154.w619656 _ hs', Complex.norm_exp, Real.log_exp]
  have w987705 : ∀ χ ∈ (Finset.univ : Finset (w471688 K M m →* ℂˣ)),
      LSeriesSummable (fun n ↦ (w928857 hm χ).v471415 n / (Real.log n : ℂ)) s :=
    fun χ _ ↦ w957102 _ hs'
  rw [finsum_congr w463900, finsum_eq_sum_of_fintype, ← Complex.re_sum, ← LSeries_sum w987705]
  have hsum := LSeriesSummable.sum w987705
  unfold LSeries
  rw [Complex.re_tsum hsum, ← (w791304 (w922367 K M m) hs).tsum_eq,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((w791304 (w922367 K M m) hs).summable.mul_left _)
    (Complex.reCLM.summable hsum)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_def, Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hc : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      norm_cast
    rw [LSeries.term_def, if_neg hn.ne', hc, Complex.div_ofReal_re, Finset.sum_apply,
      Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (w249237 hm n) (by positivity)

end v043024

end w507089

end v648205
