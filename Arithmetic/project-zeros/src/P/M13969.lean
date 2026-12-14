import Mathlib
import P.M33870
import P.M20871
import P.M60344
import P.M91847
import P.M48102
import P.M03360
import P.M43566
import P.M82430
import P.M28445
import P.M71685
import P.M67685
import P.M92301
import P.M64436

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def w657416 {F : Type} [Field F] [NumberField F] (c : w043154 F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.v471415 n / (Real.log n : ℂ) else 0

private lemma w789209 (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have w463900 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le w463900),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 w463900

private lemma w719890 {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma w822748 {F : Type} [Field F] [NumberField F] (c : w043154 F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (w657416 c T) s := by
  refine w719890 (c.w315403 hs) (Real.log 2)⁻¹ fun n => ?_
  unfold w657416
  split_ifs
  · exact w789209 _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma w332069 {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have w713276 : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self w713276, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, w455385⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at w455385
  exact hprime.mem_of_pow_mem _ w455385

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem w506445 (hr : w590000) (hhk : w632576)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : w043154 K) (c' : w043154 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : w305961 c' M) : w305961 c M := by
  classical
  choose d w343837 hd using fun χ : Gal(K'/K) →* ℂˣ => w981994 c (w636409.w043416 hr χ)
  obtain ⟨R, hR⟩ := w507089.w836705.w613759 (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have w337249 : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → w507089.w988379 K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp w092302
    obtain ⟨ℓ, hℓ, hmem⟩ := w332069 p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, w092302⟩, hℓ⟩, hmem⟩
  obtain ⟨A', w361005, w317664, w261018⟩ := w454555 c' T w337249
  choose A w057948 w671926 w190548 using fun χ : Gal(K'/K) →* ℂˣ => w454555 (d χ) T w337249
  obtain ⟨f', -, w261580⟩ := w434814 hhk c'
  choose F w995398 w826622 using fun χ : Gal(K'/K) →* ℂˣ => w434814 hhk (d χ)
  obtain ⟨f, E, g, -, w426862, hgd, hfe, w076856, hfg⟩ := h
  have hsum : w657416 c' T = ∑ χ ∈ w636409.w203552 K K', w657416 (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold w657416
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, w621119 hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := w533976 hr hhk hab c c' hc' d hd
  have w036682 : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ w636409.w203552 K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ w636409.w203552 K K', A χ s * F χ s =
        (if (d χ).v137734 then s - 1 else 1) * exp (LSeries (w657416 (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).w040367 s = exp (LSeries (w657416 (d χ) T) s) := w190548 χ s hs
      rw [w826622 χ s hs, ← e]
      ring
    have e' : A' s * c'.w040367 s = exp (LSeries (w657416 c' T) s) := w261018 s hs
    have hL : ∑ χ ∈ w636409.w203552 K K', LSeries (w657416 (d χ) T) s =
        LSeries (w657416 c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => w822748 (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      w261580 s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have w261428 : (1 : Gal(K'/K) →* ℂˣ) ∈ w636409.w203552 K K' := by simp [w636409.w203552]
  have w763468 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have w573381 := w636409.w337786 (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (w636409.w043416 hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from w573381, mul_one]
  refine w759860 hhk ⊤ top_ne_bot w763468 ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ w636409.w203552 K K', A χ s) * (∏ χ ∈ (w636409.w203552 K K').erase 1, F χ s) * g s,
    w995398 1, w361005.mul w426862, ?_, w826622 1, fun s hs => mul_ne_zero (w317664 s hs) (w076856 s hs), ?_⟩
  · have w239323 : Differentiable ℂ (∏ χ ∈ w636409.w203552 K K', A χ) :=
      Differentiable.finsetProd fun χ _ => w057948 χ
    have w887421 : Differentiable ℂ (∏ χ ∈ (w636409.w203552 K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => w995398 χ
    rw [Finset.prod_fn] at w239323 w887421
    exact (w239323.mul w887421).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [w261580 s hs, hfe s hs]
    have w728137 := w036682 s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) w261428, hff] at w728137
    calc F 1 s * ((∏ χ ∈ w636409.w203552 K K', A χ s) *
          (∏ χ ∈ (w636409.w203552 K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ w636409.w203552 K K', A χ s) *
          (F 1 s * ∏ χ ∈ (w636409.w203552 K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [w728137]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end v648205.w538264
