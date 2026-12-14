import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w770270

def w181772 (R : ℝ) : Set ℂ := ball (0 : ℂ) (R + 1) \ closedBall 0 R

lemma w576683 (R : ℝ) : MeasurableSet (w181772 R) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma w107048 (R : ℝ) : volume (w181772 R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma w602039 (R : ℝ) (hR : 0 ≤ R) : 0 < volume (w181772 R) := by
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos (μ := volume) ?_
  refine ⟨((R + 1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma w399403 (R : ℝ) (i : ℕ) (hi : 0 < i) : ∫ T in w181772 R, T ^ i = 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / i)) with w842274
  have w694545 : ((Circle.exp (Real.pi / i) : Circle) : ℂ) ^ i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (↑(Real.pi / i) * Complex.I) = Real.pi * Complex.I := by
      have : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' w181772 R = w181772 R := by
    ext T
    simp only [w181772, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      L.norm_map]
  have := hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding (fun T => T ^ i) (w181772 R)
  rw [hpre] at this
  simp only [w842274, rotation_apply, mul_pow, w694545] at this
  rw [integral_const_mul] at this
  linear_combination (-1 / 2 : ℂ) * this

lemma w533870 (R : ℝ) (Q : ℂ[X]) :
    ∫ T in w181772 R, Q.eval T = (volume (w181772 R)).toReal * Q.coeff 0 := by
  have hint : ∀ i, IntegrableOn (fun T : ℂ => Q.coeff i * T ^ i) (w181772 R) := fun i =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 1))
      (by fun_prop)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_eq_single 0]
  · simp [measureReal_def]
  · intro i _ hi; rw [integral_const_mul, w399403 R i (Nat.pos_of_ne_zero hi), mul_zero]
  · intro h; simp at h

lemma w525060 {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (K : ℝ) (hK : 0 < K)
    (h : ∀ c : Fin g → ℂ, ∑ b, ‖c b‖ ^ 2 ≤ K * (star c ⬝ᵥ H.mulVec c).re) :
    K⁻¹ ^ g ≤ H.det.re := by
  have hh := hH.1
  have w795422 : H.det.re = ∏ i, hh.eigenvalues i := by
    rw [hh.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod]; rfl
  rw [w795422]
  calc K⁻¹ ^ g = ∏ _i : Fin g, K⁻¹ := by simp
    _ ≤ ∏ i, hh.eigenvalues i := ?_
  gcongr with i
  have w573381 := h (hh.eigenvectorBasis i)
  have he := hh.eigenvalues_eq i
  have hn : ∑ b, ‖(hh.eigenvectorBasis i) b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hh.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hn] at w573381
  simp only [RCLike.re_to_complex] at he
  rw [← he] at w573381
  rw [inv_le_iff_one_le_mul₀' hK]; linarith

end w770270

namespace w770270

lemma w703138 {k : ℕ} {y : ℂ⸨X⸩} (h : w371391 k y) : y.order = -(k : ℤ) := by
  have hy : y ≠ 0 := by
    intro h0; have := h.1; rw [h0] at this; simp at this
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    have h1 := h.2 _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy h1

lemma w897038 {z : ℂ⸨X⸩} (hz : z ≠ 0) (h : ∀ n < 0, z.coeff n = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have h1 := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h1
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz h1

lemma w988796 {k : ℕ} {φ z : ℂ⸨X⸩} (hφ : w371391 k φ)
    (h : ∀ n < -(k : ℤ), (z * φ).coeff n = 0) : ∀ n < 0, z.coeff n = 0 := by
  intro n hn
  by_contra hz
  have w333658 : z ≠ 0 := by rintro rfl; simp at hz
  have ho : z.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hm := HahnSeries.coeff_mul_order_add_order z φ
  rw [w703138 hφ] at hm
  rw [h _ (by omega)] at hm
  have hφ1 : φ.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, w703138 hφ, hφ.1]
  rw [hφ1, mul_one] at hm
  exact HahnSeries.leadingCoeff_ne_zero.mpr w333658 hm.symm

lemma w466770 {u ω : ℂ⸨X⸩} (hu : ∀ n < 0, u.coeff n = 0) (hω : ∀ n < 0, ω.coeff n = 0) :
    (u * ω).coeff (-1) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases w038838 : ω = 0
  · simp [w038838]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 w038838]
  have := w897038 hu0 hu
  have := w897038 w038838 hω
  omega

lemma w458996 {k : ℕ} (n : ℤ) {φ y ω : ℂ⸨X⸩} (hφ : w371391 k φ) (hω : ∀ m < 0, ω.coeff m = 0)
    (hy : ∀ m < -(k : ℤ), (y - φ * HahnSeries.single (-n) 1).coeff m = 0) :
    (y * ω / φ).coeff (-1) = ω.coeff (n - 1) := by
  have w018247 : φ ≠ 0 := by
    intro h0; have := hφ.1; rw [h0] at this; simp at this
  set δ := y - φ * HahnSeries.single (-n) 1 with hδ
  have hsplit : y * ω / φ = HahnSeries.single (-n) 1 * ω + (δ / φ) * ω := by
    rw [hδ]; field_simp; ring
  have hq : ∀ m < 0, (δ / φ).coeff m = 0 := by
    apply w988796 hφ
    rw [div_mul_cancel₀ _ w018247]; exact hy
  rw [hsplit, HahnSeries.coeff_add, w466770 hq hω, add_zero]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ω) (a := n - 1) (b := -n)
  rw [show n - 1 + -n = -1 by ring, one_mul] at this
  exact this

def v878620 {R : Type} [CommRing R] (ρ : R →+* ℂ) : R⸨X⸩ →+* ℂ⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

lemma v435909 {R : Type} [CommRing R] (ρ : R →+* ℂ) (y : R⸨X⸩) : v878620 ρ y = y.map ρ := rfl

lemma w685284 {R : Type} [CommRing R] (ρ : R →+* ℂ) (P : R[X]) (φ : R⸨X⸩) :
    v878620 ρ (aeval φ P) = aeval (v878620 ρ φ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a n
  simp only [RingHom.comp_apply, w752861, v435909]
  show ρ ((HahnSeries.single (0 : ℤ) a).coeff n) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

def v832321 (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {h | ∃ M, ∀ p, ‖h p‖ ≤ M}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' c := ⟨‖c‖, fun p => le_of_eq (by simp)⟩

abbrev ev {P : Type} (p : P) : v832321 P →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (v832321 P).val.toRingHom

lemma w606511 {P : Type} (p : P) (h : v832321 P) : ev p h = (h : P → ℂ) p := rfl

lemma w800724 {P : Type} (Q : (v832321 P)[X]) (R : ℝ) :
    ∃ M, ∀ p (T : ℂ), ‖T‖ ≤ R → ‖Q.eval₂ (ev p) T‖ ≤ M := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((Q.coeff i : v832321 P) : P → ℂ) p‖ ≤ M := fun i => (Q.coeff i).2
  choose M hM using hc
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |M i| * |R| ^ i, fun p T hT => ?_⟩
  rw [eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, w606511]
  exact mul_le_mul ((hM i p).trans (le_abs_self _))
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_abs_self _)) i) (by positivity) (abs_nonneg _)

lemma w521089 {P : Type} (χ : (v832321 P)[X]) (hχ : χ.Monic) :
    ∃ R ≥ (1 : ℝ), ∀ p (T : ℂ), R ≤ ‖T‖ → 1 ≤ ‖χ.eval₂ (ev p) T‖ := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((χ.coeff i : v832321 P) : P → ℂ) p‖ ≤ M := fun i => (χ.coeff i).2
  choose M hM using hc
  set n := χ.natDegree
  set M' := ∑ i ∈ Finset.range n, |M i|
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M' + 1, by linarith, fun p T hT => ?_⟩
  have w857782 : 1 ≤ ‖T‖ := by linarith
  have hsum : ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤ M' * ‖T‖ ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, w606511]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul ((hM i p).trans (le_abs_self _)) (pow_le_pow_right₀ w857782 hi')
      (by positivity) (abs_nonneg _)
  have heval : χ.eval₂ (ev p) T = T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i := by
    conv_lhs => rw [hχ.as_sum]
    simp [eval₂_finsetSum, n]
  rw [heval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have w462571 : ‖T‖ ^ n = ‖T‖ * ‖T‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ ‖T‖ ^ (n - 1) := one_le_pow₀ w857782
  have h2 : ‖T ^ n‖ - ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤
      ‖T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ := by
    have := norm_sub_norm_le (T ^ n) (-(∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_pow, w462571] at h2
  nlinarith

end w770270

namespace w770270

lemma w069441 (u h ε : ℝ) (hε : 0 < ε) : u * h ≤ u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) := by
  have h0 : 0 ≤ (u * ε - h) ^ 2 / (2 * ε) := by positivity
  have e : (u * ε - h) ^ 2 / (2 * ε) = u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) - u * h := by
    field_simp; ring
  linarith

lemma w308417 {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : ∀ ε > 0, q ≤ α * ε + β / ε) : q ^ 2 ≤ 4 * α * β := by
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  have h1 := h (q / (2 * α)) (by positivity)
  have e1 : β / (q / (2 * α)) = 2 * α * β / q := by field_simp
  have e2 : α * (q / (2 * α)) = q / 2 := by field_simp
  rw [e1, e2] at h1
  have h3 : q / 2 ≤ 2 * α * β / q := by linarith
  rw [le_div_iff₀ hpos] at h3
  nlinarith

lemma w043860 {A : Subalgebra ℂ ℂ⸨X⸩} (φ a y : A) (D Q : ℂ[X]) (k : ℕ) (B R : ℝ)
    (hR : 0 ≤ R) (hD : D ≠ 0) (hB0 : 0 < B) (hk : 0 < k)
    (hQ : ∀ᶠ T in cofinite, ∑ᶠ x ∈ w715738 φ T, x y * x a = D.eval T * Q.eval T)
    (hfin : ∀ᶠ T in cofinite, (w715738 φ T).Finite ∧ (w715738 φ T).ncard ≤ k)
    (hB : ∀ T ∈ w181772 R, ∀ x ∈ w715738 φ T, ‖x y‖ ≤ B) (hE : w075430 φ a D ≠ ⊤) :
    ‖Q.coeff 0‖ ^ 2 * (volume (w181772 R)).toReal ≤ k * B ^ 2 * (w075430 φ a D).toReal := by
  set V := (volume (w181772 R)).toReal with hV
  have w661260 : 0 < V := ENNReal.toReal_pos (w602039 R hR).ne' (w107048 R).ne
  set E := (w075430 φ a D).toReal with w730890
  have w076856 : 0 ≤ E := ENNReal.toReal_nonneg
  set G : ℂ → ℝ≥0∞ := fun T => ∑' x : w715738 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 with hG
  have w697885 : w075430 φ a D = ∫⁻ T, G T := rfl
  have hD' : ∀ᶠ T in cofinite, D.eval T ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Polynomial.finite_setOfPred_isRoot hD).subset (fun T hT => by simpa using hT)
  have w926297 := hD'.and (hQ.and hfin)
  rw [Filter.eventually_cofinite] at w926297
  have hae : ∀ᵐ T ∂volume, D.eval T ≠ 0 ∧
      (∑ᶠ x ∈ w715738 φ T, x y * x a = D.eval T * Q.eval T) ∧
      ((w715738 φ T).Finite ∧ (w715738 φ T).ncard ≤ k) := by
    rw [ae_iff]; exact w926297.measure_zero _
  have w036682 : ∀ ε > 0, ‖Q.coeff 0‖ ≤ (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
    intro ε hε
    set c1 := k * B ^ 2 * ε / 2 with hc1
    have w167635 : ∀ᵐ T ∂(volume.restrict (w181772 R)), ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (w576683 R)] with
        T ⟨w432260, w869645, hf, hk'⟩ w710683
      set Fs := hf.toFinset with hFs
      have w232560 : G T = ∑ x ∈ Fs, ‖x a / D.eval T‖ₑ ^ 2 := by
        simp only [hG]
        rw [tsum_subtype (w715738 φ T) (fun x => ‖x a / D.eval T‖ₑ ^ 2)]
        rw [tsum_eq_sum (s := Fs) (fun x hx => Set.indicator_of_notMem (by simpa [hFs] using hx) _)]
        exact Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (by simpa [hFs] using hx) _)
      have hQe : Q.eval T = ∑ x ∈ Fs, x y * (x a / D.eval T) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf] at w869645
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, w869645]
        field_simp
      have hcard : (Fs.card : ℝ) ≤ k := by
        rw [hFs, ← Set.ncard_eq_toFinset_card _ hf]; exact_mod_cast hk'
      have w688553 : ‖Q.eval T‖ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
        rw [hQe]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ x ∈ Fs, ‖x y * (x a / D.eval T)‖
            ≤ ∑ x ∈ Fs, (B ^ 2 * ε / 2 + ‖x a / D.eval T‖ ^ 2 / (2 * ε)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_mul]
              have hxp : x ∈ w715738 φ T := by simpa [hFs] using hx
              calc ‖x y‖ * ‖x a / D.eval T‖ ≤ B * ‖x a / D.eval T‖ :=
                    mul_le_mul_of_nonneg_right (hB T w710683 x hxp) (norm_nonneg _)
                _ ≤ _ := w069441 _ _ _ hε
          _ = Fs.card * (B ^ 2 * ε / 2) + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
          _ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [hc1]
              have : (Fs.card : ℝ) * (B ^ 2 * ε / 2) ≤ k * (B ^ 2 * ε / 2) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              linarith
      rw [w232560]
      refine (ENNReal.ofReal_le_ofReal w688553).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint : ∫⁻ T in w181772 R, ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 * volume (w181772 R) + ENNReal.ofReal (1 / (2 * ε)) * w075430 φ a D := by
      calc _ ≤ ∫⁻ T in w181772 R, (ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T) :=
            lintegral_mono_ae w167635
        _ = ENNReal.ofReal c1 * volume (w181772 R) +
              ENNReal.ofReal (1 / (2 * ε)) * ∫⁻ T in w181772 R, G T := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [w697885]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
    have hfinite : ENNReal.ofReal c1 * volume (w181772 R) + ENNReal.ofReal (1 / (2 * ε)) * w075430 φ a D
        ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (w107048 R).ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩
    have h3 := ENNReal.toReal_mono hfinite hint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (w107048 R).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
    have h1 : ‖Q.coeff 0‖ * V = ‖∫ T in w181772 R, Q.eval T‖ := by
      rw [w533870, norm_mul, Complex.norm_real, Real.norm_of_nonneg w661260.le]; ring
    have h2 := norm_integral_le_lintegral_norm (μ := volume.restrict (w181772 R)) (fun T => Q.eval T)
    rw [← h1] at h2
    have h4 : ‖Q.coeff 0‖ * V ≤ c1 * V + 1 / (2 * ε) * E := by
      rw [← hV, ← w730890] at h3; linarith
    have h5 : ‖Q.coeff 0‖ ≤ c1 + (1 / (2 * ε) * E) / V := by
      rw [← sub_nonneg]
      have : c1 + (1 / (2 * ε) * E) / V - ‖Q.coeff 0‖ =
          (c1 * V + 1 / (2 * ε) * E - ‖Q.coeff 0‖ * V) / V := by field_simp
      rw [this]; apply div_nonneg (by linarith) w661260.le
    have e : c1 + (1 / (2 * ε) * E) / V = (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
      rw [hc1]; field_simp
    linarith
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have := w308417 (norm_nonneg _) (by positivity) (by positivity) w036682
  have e : 4 * (k * B ^ 2 / 2) * (E / (2 * V)) = k * B ^ 2 * E / V := by field_simp; ring
  rw [e, le_div_iff₀ w661260] at this
  linarith

end w770270

namespace w770270

lemma v913201 (w686387 : w742786.w325526) {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g)
    (hC : C.v225906) (j : ℕ) (hj : 2 * g ≤ j) : w371391 j (C.f j) := by
  have w328243 : j ∉ C.w658876 := fun h => by have := (hC.range j h).2; omega
  refine ⟨?_, fun n hn => (w686387 g R C hC).2.2.1 j n hn (by push_cast; omega)⟩
  simpa using hC.w730648 j w328243 j w328243

lemma w413343 {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

def lift {g : ℕ} (C : w569116 ℂ g) (n : ℕ) : C.ring :=
  ∑ i ∈ Finset.range (n + 1),
    algebraMap ℂ C.ring (C.c (2 * g) ((n - i : ℕ) : ℤ)) * ⟨C.f (2 * g + i), w413343 C _⟩

lemma w811162 {g : ℕ} (C : w569116 ℂ g) (n : ℕ) : (lift C n).1 =
    ∑ i ∈ Finset.range (n + 1), C.c (2 * g) ((n - i : ℕ) : ℤ) • C.f (2 * g + i) := by
  unfold lift
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w075639]

lemma w605182 (w686387 : w742786.w325526) {g : ℕ} (C : w569116 ℂ g) (hC : C.v225906) (n : ℕ) :
    ∀ m < -((2 * g : ℕ) : ℤ),
      ((lift C n).1 - C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m = 0 := by
  intro m hm
  have h3 := (w686387 g ℂ C hC).2.2.1
  have w295639 := v913201 w686387 C hC (2 * g) le_rfl
  have hng : ∀ j, 2 * g ≤ j → j ∉ C.w658876 := fun j hj h => by have := (hC.range j h).2; omega
  rw [w811162, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hmul : (C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m =
      (C.f (2 * g)).coeff (m + n) := by
    have := HahnSeries.coeff_mul_single_add (x := C.f (2 * g)) (r := (1 : ℂ)) (a := m + n)
      (b := -(n : ℤ))
    rw [show m + n + -(n : ℤ) = m by ring, mul_one] at this
    exact this
  rw [hmul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases w800715 : m < -((2 * g + n : ℕ) : ℤ)
  · rw [Finset.sum_eq_zero, w295639.2 _ (by push_cast at w800715 ⊢; omega)]
    · simp
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h3 (2 * g + i) m (by push_cast at w800715 ⊢; omega) (by push_cast at hm ⊢; omega), mul_zero]
  · push Not at w800715
    set i0 := (-m - 2 * g).toNat with w802658
    have w820221 : m = -((2 * g + i0 : ℕ) : ℤ) := by push_cast at hm w800715 ⊢; omega
    have w573315 : i0 ≤ n := by push_cast at hm w800715 ⊢; omega
    rw [Finset.sum_eq_single i0]
    · rw [w820221, hC.w730648 _ (hng _ (by omega)) _ (hng _ (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one,
        w569116.c]
      rw [sub_eq_zero]
      congr 1
      push_cast [Nat.cast_sub w573315]
      ring
    · intro i _ w713276
      rw [w820221, hC.w730648 _ (hng _ (by omega)) _ (hng _ (by omega)), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end w770270

namespace w770270

lemma w166325 {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (c : Fin g → ℂ) :
    0 ≤ (star c ⬝ᵥ H.mulVec c).re := by
  have := hH.posSemidef.dotProduct_mulVec_nonneg c
  exact (by simpa using (Complex.le_def.mp this).1)

set_option maxHeartbeats 800000 in
theorem v044035 : w791834 := by
  intro _hL hE hF w575570 g C hg w887369
  obtain ⟨r, hr, hdiff, w107972⟩ := w887369
  have w532320 : 0 < 2 * g := by omega
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, w532320⟩⟩
  have w686387 := hE.w357698
  set P : Set ℂ := closedBall (0 : ℂ) (r / 2) with w799076
  have w993096 : ∀ p : P, (p : ℂ) ∈ ball (0 : ℂ) r :=
    fun p => closedBall_subset_ball (by linarith) p.2
  have : Nonempty P := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
  have hcb : ∀ j (w : ℤ), (fun p : P => (C p).c j w) ∈ w770270.v832321 P := by
    intro j w
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
      ((hdiff j w).continuousOn.mono (closedBall_subset_ball (by linarith)))
    exact ⟨M, fun p => hM p p.2⟩
  have w940719 : ∀ p : P, (C p).v225906 ∧ (C p).w658876 = (C 0).w658876 :=
    fun p => ⟨(w107972 p (w993096 p)).2, (w107972 p (w993096 p)).1⟩
  obtain ⟨C₀, w841912, hC₀⟩ := hE.family g P (w770270.v832321 P) (C 0).w658876 (fun p => C p) w940719 hcb
  have hf : ∀ (p : P) j, (C p).f j = w770270.v878620 (w770270.ev p) (C₀.f j) :=
    fun p j => by rw [← hC₀ p]; rfl
  obtain ⟨χ, hχ, hq, -⟩ := hE.lattice g (2 * g) _ C₀ (C₀.f (2 * g)) w841912 w532320
    (w770270.w413343 C₀ _) (w770270.v913201 w686387 C₀ w841912 _ le_rfl)
  have w423175 : ∀ a0 a1 : Fin (2 * g), ∃ q : Fin (2 * g) → (w770270.v832321 P)[X],
      aeval (C₀.f (2 * g)) χ * (C₀.f (2 * g + a0) * C₀.f (2 * g + a1)) =
        ∑ a, aeval (C₀.f (2 * g)) (q a) * C₀.f (2 * g + a) :=
    fun a0 a1 => hq _ (Subalgebra.mul_mem _ (w770270.w413343 C₀ _)
      (w770270.w413343 C₀ _))
  choose q w423175 using w423175
  obtain ⟨R, hR1, w212165⟩ := w770270.w521089 χ hχ
  have hqb : ∀ a0 a1 a, ∃ M, ∀ (p : P) (T : ℂ), ‖T‖ ≤ R + 1 →
      ‖(q a0 a1 a).eval₂ (w770270.ev p) T‖ ≤ M :=
    fun a0 a1 a => w770270.w800724 _ _
  choose Mq hMq using hqb
  set w919769 := ∑ a0, ∑ a1, ∑ a, |Mq a0 a1 a| with w083861
  have w741374 : 0 ≤ w919769 := by positivity
  have hsub : ∀ a0 a1, ∑ a, |Mq a0 a1 a| ≤ w919769 := by
    intro a0 a1
    calc ∑ a, |Mq a0 a1 a| ≤ ∑ w317265, ∑ a, |Mq a0 w317265 a| :=
          Finset.single_le_sum (f := fun w317265 => ∑ a, |Mq a0 w317265 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a1)
      _ ≤ w919769 := Finset.single_le_sum (f := fun w308026 => ∑ w317265, ∑ a, |Mq w308026 w317265 a|)
            (fun _ _ => by positivity) (Finset.mem_univ a0)
  have w593734 : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ w770270.w181772 R →
      x ⟨(C p).f (2 * g), w770270.w413343 _ _⟩ = T → ∀ a : Fin (2 * g),
        ‖x ⟨(C p).f (2 * g + a), w770270.w413343 _ _⟩‖ ≤ w919769 := by
    intro p x T hT w254762
    set v : Fin (2 * g) → ℂ := fun a => x ⟨(C p).f (2 * g + a), w770270.w413343 _ _⟩
      with w573381
    have hrel : ∀ a0 a1, χ.eval₂ (w770270.ev p) T * (v a0 * v a1) =
        ∑ a, (q a0 a1 a).eval₂ (w770270.ev p) T * v a := by
      intro a0 a1
      have h := congrArg (w770270.v878620 (w770270.ev p)) (w423175 a0 a1)
      simp only [map_mul, map_sum, w770270.w685284, ← hf] at h
      have hA : aeval (⟨(C p).f (2 * g), w770270.w413343 _ _⟩ : (C p).ring)
            (χ.map (w770270.ev p)) *
          ((⟨(C p).f (2 * g + a0), w770270.w413343 _ _⟩ : (C p).ring) *
            ⟨(C p).f (2 * g + a1), w770270.w413343 _ _⟩) =
          ∑ a, aeval (⟨(C p).f (2 * g), w770270.w413343 _ _⟩ : (C p).ring)
            ((q a0 a1 a).map (w770270.ev p)) *
            ⟨(C p).f (2 * g + a), w770270.w413343 _ _⟩ := by
        apply Subtype.ext
        push_cast [aeval_subalgebra_coe]
        exact h
      have hx := congrArg x hA
      simp only [map_mul, map_sum, ← aeval_algHom_apply, w254762] at hx
      simpa [coe_aeval_eq_eval, eval_map, w573381] using hx
    obtain ⟨am, ham⟩ := Finite.exists_max (fun a => ‖v a‖)
    have w961853 : v ⟨0, w532320⟩ = T := by simp [w573381, w254762]
    have w789912 : R < ‖T‖ ∧ ‖T‖ < R + 1 := by
      simp only [w770270.w181772, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le] at hT
      exact ⟨hT.2, hT.1⟩
    have hvm : 0 < ‖v am‖ := lt_of_lt_of_le (by rw [w961853]; linarith) (ham ⟨0, w532320⟩)
    intro a0
    have h1 : 1 ≤ ‖χ.eval₂ (w770270.ev p) T‖ := w212165 p T w789912.1.le
    have h2 : ‖χ.eval₂ (w770270.ev p) T‖ * ‖v a0‖ * ‖v am‖ ≤ w919769 * ‖v am‖ := by
      have := congrArg norm (hrel a0 am)
      rw [norm_mul, norm_mul, ← mul_assoc] at this
      rw [this]
      calc ‖∑ a, (q a0 am a).eval₂ (w770270.ev p) T * v a‖
          ≤ ∑ a, ‖(q a0 am a).eval₂ (w770270.ev p) T‖ * ‖v a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a, |Mq a0 am a| * ‖v am‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul ((hMq a0 am a p T w789912.2.le).trans (le_abs_self _)) (ham a) (norm_nonneg _)
              (abs_nonneg _)
        _ = (∑ a, |Mq a0 am a|) * ‖v am‖ := by rw [Finset.sum_mul]
        _ ≤ w919769 * ‖v am‖ := mul_le_mul_of_nonneg_right (hsub a0 am) (norm_nonneg _)
    have h3 : ‖χ.eval₂ (w770270.ev p) T‖ * ‖v a0‖ ≤ w919769 := le_of_mul_le_mul_right h2 hvm
    calc ‖v a0‖ ≤ ‖χ.eval₂ (w770270.ev p) T‖ * ‖v a0‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ w919769 := h3
  have w351557 : ∀ w : ℕ, ∃ M, ∀ p : P, ‖(C p).c (2 * g) (w : ℤ)‖ ≤ M := fun w => hcb (2 * g) w
  choose w229605 w406952 using w351557
  set w433566 := ∑ w ∈ Finset.range (2 * g + 1), |w229605 w| with w108080
  have w736570 : 0 ≤ w433566 := by positivity
  obtain ⟨B, w332491⟩ : ∃ B : ℝ, B = 2 * g * w433566 * w919769 + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [w332491]; positivity
  have w362322 : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ w770270.w181772 R →
      x ⟨(C p).f (2 * g), w770270.w413343 _ _⟩ = T → ∀ n < 2 * g,
        ‖x (w770270.lift (C p) n)‖ ≤ B := by
    intro p x T hT w254762 n hn
    simp only [w770270.lift, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖(C p).c (2 * g) ((n - i : ℕ) : ℤ) *
          x ⟨(C p).f (2 * g + i), w770270.w413343 _ _⟩‖
        ≤ ∑ i ∈ Finset.range (n + 1), w433566 * w919769 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < 2 * g := by have := Finset.mem_range.mp hi; omega
          rw [norm_mul]
          refine mul_le_mul ?_ (w593734 p x T hT w254762 ⟨i, hi'⟩) (norm_nonneg _) w736570
          calc _ ≤ |w229605 (n - i)| := (w406952 (n - i) p).trans (le_abs_self _)
            _ ≤ w433566 := Finset.single_le_sum (f := fun w => |w229605 w|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.mpr (by omega))
      _ = (n + 1) * (w433566 * w919769) := by simp
      _ ≤ B := by
          have : ((n : ℝ) + 1) ≤ 2 * g := by exact_mod_cast hn
          have : 0 ≤ w433566 * w919769 := by positivity
          rw [w332491]; nlinarith
  obtain ⟨V, w885043⟩ : ∃ V : ℝ, V = (volume (w770270.w181772 R)).toReal := ⟨_, rfl⟩
  have hV : 0 < V := w885043 ▸ ENNReal.toReal_pos (w770270.w602039 R (by linarith)).ne'
    (w770270.w107048 R).ne
  have w572701 : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ H, w626629 (C s) H → ∀ (c : Fin g → ℂ) (b : Fin g),
      ‖c b‖ ^ 2 * V ≤ ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re := by
    intro s hs H hH c b
    set p : P := ⟨s, ball_subset_closedBall hs⟩ with hp
    have hvs : (C s).v225906 := (w940719 p).1
    set Φ : (C s).ring := ⟨(C s).f (2 * g), w770270.w413343 _ _⟩ with hΦ
    set f1 : (C s).ring := ⟨(C s).f (2 * g + 1), w770270.w413343 _ _⟩ with hf1
    have w473837 : w060579 (C s).ring g := hE.w340082.1 g (C s) hvs
    have w598900 : w371391 (2 * g) Φ.1 := w770270.v913201 w686387 _ hvs _ le_rfl
    have w026171 : w371391 (2 * g + 1) f1.1 := w770270.v913201 w686387 _ hvs _ (by omega)
    have w326116 := hF g (C s) hvs
    set ω := ∑ i, c i • v066965 (C s) i with hω
    have hωc : ∀ a, ω.coeff (v585129 (C s) a - 1 : ℤ) = c a := by
      intro a
      rw [hω, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, w326116.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have w365541 : ω ∈ w382262 (C s).ring := by
      rw [w326116.2.1]
      simp_rw [hωc]
      exact hω
    obtain ⟨D, w296089⟩ : ∃ D, w184541 (2 * g) Φ D := by
      obtain ⟨D, ⟨-, hD⟩, -⟩ := (hE.w670793 _ g (2 * g) Φ f1 w473837 w532320 w598900 w026171).1
      exact ⟨D, hD⟩
    have hdu := w575570 _ g (2 * g) Φ f1 ω w473837 w532320 w598900 w026171
    obtain ⟨a', hrep⟩ := (hdu.1 w365541.2).1 D w296089
    have hpos : 1 ≤ v585129 (C s) b ∧ v585129 (C s) b < 2 * g := by
      have w455385 : v585129 (C s) b ∈ ((C s).w658876 : Set ℕ) := by rw [← w326116.2.2.1.2.2]; exact ⟨b, rfl⟩
      have hmem : v585129 (C s) b ∈ (C s).w658876 := Finset.mem_coe.mp w455385
      exact hvs.range _ hmem
    obtain ⟨Q, w307765, hQ⟩ := (hdu.1 w365541.2).2 a' D (w770270.lift (C s) (v585129 (C s) b)) hrep
    have hres : ((w770270.lift (C s) (v585129 (C s) b)).1 * ω / Φ.1).coeff (-1) = c b := by
      rw [w770270.w458996 (k := 2 * g) (v585129 (C s) b : ℤ) w598900 w365541.1
        (w770270.w605182 w686387 (C s) hvs _), ← hωc b]
    have w894379 : ‖Q.coeff 0‖ = ‖c b‖ := by rw [w307765, hres, norm_neg]
    have w156420 := hH.2 c Φ a' D (by rw [w770270.w703138 w598900]; omega) hrep
    have hfin : ∀ᶠ T in cofinite, (w715738 Φ T).Finite ∧ (w715738 Φ T).ncard ≤ 2 * g := by
      have w204204 := hE.w474180 _ g (2 * g) Φ f1 w473837 w532320 w598900 w026171
      obtain ⟨c0, hc0, -⟩ := w204204.2.1
      have hu := w204204.2.2.2 0 (c0, Fin.elim0) hc0
      filter_upwards [hu.1] with T hT
      refine ⟨w204204.2.2.1 T, ?_⟩
      obtain ⟨-, w795580, hbij⟩ := hu.2 T
      rw [(hbij hT).ncard_eq]
      exact (Polynomial.ncard_rootSet_le _ _).trans w795580.le
    have hB' : ∀ T ∈ w770270.w181772 R, ∀ x ∈ w715738 Φ T,
        ‖x (w770270.lift (C s) (v585129 (C s) b))‖ ≤ B :=
      fun T hT x hx => w362322 p x T hT hx _ hpos.2
    have w553300 : w075430 Φ a' D ≠ ⊤ := by rw [w156420]; exact ENNReal.ofReal_ne_top
    have w596958 := w770270.w043860 Φ a' _ D Q (2 * g) B R (by linarith) hrep.1 hB0 w532320
      hQ hfin hB' w553300
    rw [w156420, w894379, ENNReal.toReal_ofReal (w770270.w166325 H hH.1 c), ← w885043] at w596958
    exact w596958
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = g * (((2 * g : ℕ) : ℝ) * B ^ 2) / V := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K⁻¹ ^ g, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 2)] with s hs H hH
  apply w770270.w525060 H hH.1 K hK0
  intro c
  calc ∑ b, ‖c b‖ ^ 2
      ≤ ∑ _b : Fin g, ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re / V := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [le_div_iff₀ hV]; exact w572701 s hs H hH c b
    _ = K * (star c ⬝ᵥ H.mulVec c).re := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
        ring

end w770270

theorem w770270 : w791834 := by
  exact w770270.v044035

end w439130.w705092.w303889
