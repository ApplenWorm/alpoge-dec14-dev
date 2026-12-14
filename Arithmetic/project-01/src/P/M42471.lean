import P.M05673
import P.M14363
import P.M80294

noncomputable section

open Polynomial

namespace w439130.w733592.w096420

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem w001718 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : w628129 k (x * y) = w628129 k x + w628129 k y := by
  simp only [w628129, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

theorem w372639 {x : L} (hx : x ≠ 0) (e : ℕ) : w628129 k (x ^ e) = (e : L) • w628129 k x := by
  rcases e with _ | e
  · simp [w628129]
  simp only [w628129, Derivation.leibniz_pow, smul_smul, ← Nat.cast_smul_eq_nsmul L]
  congr 1
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem v614152 {O : ValuationSubring L} {l : L → ℚ} (hl : w030926 O l) {x : L} (hx : x ≠ 0) (e : ℕ) :
    l (x ^ e) = e * l x := by
  induction e with
  | zero => simpa using hl.2 1 (by simp)
  | succ e ih =>
    rw [pow_succ, hl.1 _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem v944768 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : c ∈ O)
    {v : Ω[L⁄k] × L} (w573381 : v ∈ w756942 k O l E) : c • v ∈ w756942 k O l E :=
  Submodule.smul_mem _ (⟨c, hc⟩ : O) w573381

theorem w026398 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} :
    ((0 : Ω[L⁄k]), (0 : L)) ∈ w756942 k O l E :=
  (w756942 k O l E).zero_mem

theorem v495018 {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L) q]; exact hk _

theorem w370787 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ w756942 k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem w793681 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {a : L} (ha : a ∈ E) (ha0 : a ≠ 0) :
    (w628129 k a, (l a : L)) ∈ w756942 k O l E :=
  Submodule.subset_span (Or.inl ⟨a, ⟨ha, ha0⟩, rfl⟩)

theorem w508388 {l : L → ℚ} {a : L} (ha0 : a ≠ 0) :
    a • (w628129 k a, (l a : L)) = (KaehlerDifferential.D k L a, a * (l a : L)) := by
  ext
  · simp [w628129, smul_smul, mul_inv_cancel₀ ha0]
  · simp

theorem w547637 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    (hl : w030926 O l) {a : L} (ha : a ∈ E) (w278159 : a ∈ O) :
    (KaehlerDifferential.D k L a, (0 : L)) ∈ w756942 k O l E := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero]; exact w026398
  have h1 := v944768 w278159 (w793681 (k := k) (l := l) (O := O) ha ha0)
  rw [w508388 ha0] at h1
  have h2 : ((0 : Ω[L⁄k]), a * (l a : L)) ∈ w756942 k O l E := by
    rcases (O.valuation_le_one_iff a).2 w278159 |>.lt_or_eq with hlt | heq
    · apply w370787
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (v495018 hk _))).trans_lt hlt
    · rw [hl.2 a heq, Rat.cast_zero, mul_zero]; exact w026398
  have := Submodule.sub_mem _ h1 h2
  simpa using this

theorem w307714 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {μ : L} (hμ : O.valuation μ < 1) {ω : Ω[L⁄k]} (hω : ω ∈ v922057 k O E) :
    (μ • ω, (0 : L)) ∈ w756942 k O l E := by
  have w914409 : μ ∈ O := (O.valuation_le_one_iff _).1 hμ.le
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases ha0 : a = 0
    · subst ha0; simp only [w628129, map_zero, smul_zero]; exact w026398
    have h1 := v944768 w914409 (w793681 (k := k) (l := l) (O := O) ha ha0)
    have h2 : ((0 : Ω[L⁄k]), μ * (l a : L)) ∈ w756942 k O l E := by
      apply w370787
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (v495018 hk _))).trans_lt hμ
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    ext <;> simp
  | zero => simp only [smul_zero]; exact w026398
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    ext <;> simp [smul_add]
  | smul r x _ hx =>
    have := Submodule.smul_mem _ r hx
    convert this using 1
    ext
    · simp only [Prod.smul_fst]
      rw [smul_comm]
    · simp

theorem w773583 {E : IntermediateField k L} (Q : E[X]) (x : L) :
    KaehlerDifferential.D k L (aeval x Q) = aeval x (derivative Q) • KaehlerDifferential.D k L x +
      ∑ i ∈ Finset.range (Q.natDegree + 1), x ^ i • KaehlerDifferential.D k L (Q.coeff i : L) := by
  set P := Q.map (algebraMap E L)
  have h1 : aeval x Q = P.eval x := by rw [aeval_def, eval₂_eq_eval_map]
  have h2 : aeval x (derivative Q) = (derivative P).eval x := by
    rw [aeval_def, eval₂_eq_eval_map, derivative_map]
  have hn : P.natDegree = Q.natDegree := natDegree_map _
  have hc : ∀ i, P.coeff i = (Q.coeff i : L) := fun i => coeff_map _ _
  rw [h1, h2, eval_eq_sum_range, derivative_eval, sum_over_range _ (by simp), hn]
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hc, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]

theorem w439887 {E : IntermediateField k L} {x : L} (hx : IsAlgebraic E x) (Q : E[X]) :
    IsAlgebraic E (aeval x Q) := by
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  have : Algebra.adjoin E {x} ≤ integralClosure E L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  exact this (aeval_mem_adjoin_singleton E x)

theorem w656191 [CharZero k] [IsAlgClosed L] (alg : w583400) {O : ValuationSubring L} {l : L → ℚ}
    {E : IntermediateField k L} (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : w030926 O l) {ε : L}
    (hε : O.valuation ε = 1) (w458937 : IsAlgebraic E ε) : (w628129 k ε, (0 : L)) ∈ w756942 k O l E := by
  obtain ⟨Q, w960047, w544475, w308868⟩ := w037921 hk hε (w698486 hε w458937)
  have w355820 : ε ∈ O := (O.valuation_le_one_iff _).1 hε.le
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have w132566 : (KaehlerDifferential.D k L (aeval ε Q), (0 : L)) ∈ w756942 k O l E := by
    by_cases hμ0 : aeval ε Q = 0
    · rw [hμ0, map_zero]; exact w026398
    have w119982 : w628129 k (aeval ε Q) ∈ v922057 k O E := alg k L O E _ hk (w439887 w458937 Q)
    have := w307714 (l := l) hk w544475 w119982
    convert this using 2
    simp [w628129, smul_smul, mul_inv_cancel₀ hμ0]
  have hsum : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ε ^ i • (KaehlerDifferential.D k L (Q.coeff i : L), (0 : L))) ∈ w756942 k O l E :=
    Submodule.sum_mem _ fun i _ => v944768 (pow_mem w355820 i) (w547637 hk hl (Q.coeff i).2 (w960047 i))
  have w137697 : (aeval ε (derivative Q) • KaehlerDifferential.D k L ε, (0 : L)) ∈ w756942 k O l E := by
    have := Submodule.sub_mem _ w132566 hsum
    convert this using 1
    rw [w773583]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hu0 : aeval ε (derivative Q) ≠ 0 := by intro h; rw [h, map_zero] at w308868; exact zero_ne_one w308868
  have hunit : (aeval ε (derivative Q) * ε)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, w308868, hε]; simp
  have := v944768 hunit w137697
  convert this using 1
  ext
  · simp only [w628129, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

end w439130.w733592.w096420

namespace w439130.w733592

open w096420 in
theorem w949401 : w739175 := by
  intro alg k L _ _ _ _ _ O l E y hk hl hy w716559
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨e, he, a, w931121, ha0, w573381⟩ := w183267 (O := O) hy w716559
  have w446436 : y ^ e ≠ 0 := pow_ne_zero _ hy
  set ε := y ^ e / a with w262948
  have hε0 : ε ≠ 0 := div_ne_zero w446436 ha0
  have hε : O.valuation ε = 1 := by
    rw [w262948, map_div₀, w573381, div_self]
    exact (Valuation.ne_zero_iff _).2 ha0
  have w505098 : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, w931121⟩ : E)
  have w458937 : IsAlgebraic E ε := by
    rw [isAlgebraic_iff_isIntegral] at w716559 w505098 ⊢
    rw [w262948, div_eq_mul_inv]
    exact (w716559.pow e).mul w505098.inv
  have h1 := w656191 alg hk hl hε w458937
  have h2 : (w628129 k a, (l a : L)) ∈ w756942 k O l E := w793681 w931121 ha0
  have w449521 : y ^ e = a * ε := by rw [w262948, mul_div_cancel₀ _ ha0]
  have w804400 : l ε = 0 := hl.2 ε hε
  have w842380 : (e : L) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have key : (w628129 k y, (l y : L)) = (e : L)⁻¹ • ((w628129 k a, (l a : L)) + (w628129 k ε, (0 : L))) := by
    have hd : w628129 k a + w628129 k ε = (e : L) • w628129 k y := by
      rw [← w001718 ha0 hε0, ← w449521, w372639 hy]
    have hl' : (l a : L) = (e : L) * (l y : L) := by
      have := v614152 hl hy e
      rw [w449521, hl.1 _ _ ha0 hε0, w804400, add_zero] at this
      rw [this]; push_cast; ring
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, hd, smul_smul, inv_mul_cancel₀ w842380, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, add_zero, hl', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ w842380,
        one_mul]
  rw [key]
  refine v944768 ?_ (Submodule.add_mem _ h2 h1)
  have : (e : L)⁻¹ = algebraMap k L (e : k)⁻¹ := by simp
  rw [this]; exact hk _

end w439130.w733592
