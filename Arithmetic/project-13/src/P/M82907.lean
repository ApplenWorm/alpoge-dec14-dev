import P.M85888

noncomputable section
namespace w439130.F
open NumberField UniqueFactorizationMonoid
open w357961.w560388.w574028 (ex v500975 v485831)

namespace w630968

theorem w569734 {r v : ℕ} (w573381 : 0 < v) (h : v ≤ r ^ 2) : ex r (v500975 r v) = v ∧
    v485831 r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => w573381.ne' (congrArg Fin.val e)
  simp only [ex, v500975, v485831, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem w263456 {r v : ℕ} (h : r ^ 2 < v) : ex r (v500975 r v) = r ∧ v485831 r v = v / r := by
  simp only [ex, v500975, v485831, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem w369998 {r v : ℕ} (w573381 : 0 < v) : ex r (v500975 r v) * v485831 r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(w569734 w573381 h).2, (w569734 w573381 h).1, mul_one]
  · rw [(w263456 h).2, (w263456 h).1]
    exact Nat.mul_div_le v r

theorem w882745 {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (w573381 : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (v500975 r v) : ℝ) - 1) * v485831 r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(w569734 w573381 h).2, (w569734 w573381 h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(w263456 h).2, (w263456 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def w473848 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with v500975 r ((normalizedFactors I).count P) = j,
    P ^ v485831 r ((normalizedFactors I).count P)

theorem v187725 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem v830223 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

theorem w026793 (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem w652921 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem w847397 (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, w473848 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (v500975 r ((normalizedFactors I).count P)) * v485831 r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => v500975 r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [w473848, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem w177757 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (w473848 r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with v500975 r ((normalizedFactors I).count P) = j,
        (v485831 r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [w473848]
  exact w026793 _ _ fun P hP => v830223 (Finset.mem_filter.1 hP).1

end w630968

open w630968 in
theorem w533247 : w475321 := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨w473848 r I, ?_, ?_⟩
  · rw [w847397]
    conv_rhs => rw [← w652921 hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (w369998 (v187725 hP))
  · have w621234 : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← w652921 hI]
      exact w026793 _ _ fun P hP => v830223 hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (w473848 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (v500975 r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((v485831 r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [w177757, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => v500975 r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, w621234, w538677, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := w882745 hr1 (v187725 hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

end w439130.F
