import P.M25305

section

noncomputable section
namespace w403962.w820376.v625783
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem w820033 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : w759676.v367619 w q)
    :
    0 < w759676.w481559 w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [w759676.w481559]
  omega

private theorem w669276 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : w759676.w481559 w z ≤
        w759676.w481559 w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [w759676.w481559, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem v232594 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    w759676.w481559 w (y * z) = w759676.w481559 w y + w759676.w481559 w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [w759676.w481559, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem w656026 {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : w759676.w481559 w (∏ i ∈ t, f i) = ∑ i ∈ t, w759676.w481559
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w759676.w481559]
  | insert a t ha ih =>
    have w220781 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      v232594 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 w220781), ih w220781]

private theorem w739293 {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    w759676.w481559 w (u • y) = w759676.w481559 w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, w759676.w481559, Units.smul_def]

theorem w318693 : w162977 := by
  intro L _ _ w q s N β ℓ hw hℓ hN w557112
  classical
  have hc : (0 : ℝ) < (w759676.w481559 w (q : L) : ℝ) := by exact_mod_cast w820033 hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with w467053
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact w557112 ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have w728137 : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [w467053, h])
    exact fun i => Finset.prod_ne_zero_iff.1 w728137 i (Finset.mem_univ i)
  have w472461 : w759676.w481559 w (t σ) = ∑ i, w759676.w481559 w (N (σ i) i) := by
    rw [w467053, w739293, w656026 _ _ fun i _ => hentry i]
  have h1 : w759676.w397832 w q (t σ) ≤ w759676.w397832 w q N.det := by
    have := w669276 w557112 ht hle
    unfold w759676.w397832
    gcongr
  have h2 : w759676.w397832 w q (t σ) = ∑ i, w759676.w397832 w q (N (σ i) i) :=
      by
    simp only [w759676.w397832, w472461, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, w759676.w397832 w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end w403962.w820376.v625783
