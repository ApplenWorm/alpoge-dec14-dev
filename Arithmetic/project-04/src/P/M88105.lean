import P.M17190

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def v466343 (t : Fin n → Fin (n + 1)) (p : v506607 n) : ℂ := ∏ l, (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l)

private lemma w635371 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w293163 (p : v506607 n) :
    ∑ t : Fin n → Fin (n + 1), ‖v466343 t p‖ ^ 2 = (1 + w142498 p) ^ n := by
  have h1 : 1 + w142498 p = ∑ i : Fin (n + 1), ‖(Fin.cons 1 p : Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, w142498]
  rw [h1, ← Fin.prod_const n, Fintype.prod_sum]
  simp [v466343, norm_prod, Finset.prod_pow]

private lemma w580011 (t : Fin n → Fin (n + 1)) (p : v506607 n) :
    ‖v466343 t p‖ ^ 2 ≤ (1 + w142498 p) ^ n := by
  rw [← w293163 p]
  exact Finset.single_le_sum (f := fun t => ‖v466343 t p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)

private lemma w772980 {U : w166840 X n} {f g : X → ℂ} (hf : U.w750543 f) (hg : U.w750543 g) :
    U.w750543 fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma w151696 (t : Fin n → Fin (n + 1)) : Differentiable ℂ (v466343 t) := by
  have h : v466343 t = ∏ l, fun p : v506607 n => (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l) := by
    funext p; simp [v466343, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ (fun f => Differentiable ℂ f) (fun f g hf hg => hf.mul hg)
    (differentiable_const 1) fun l _ => ?_
  generalize t l = i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j

private lemma w010194 (U : w166840 X n) (t : Fin n → Fin (n + 1)) : U.w750543 fun x => v466343 t (U.p x) :=
  fun _ _ hσ => (w151696 t).differentiableOn.congr fun ξ hξ => by
    simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

omit [TopologicalSpace X] in
private lemma w411174 (U : w166840 X n) (x : X) (m : ℕ) :
    Real.exp (m * U.α x) = (1 + w142498 (U.p x)) ^ m := by
  unfold w166840.α
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [w635371 (U.p x)])]

omit [TopologicalSpace X] in
private lemma w306273 (U : w166840 X n) {r : ℕ} (V : Fin r → X → ℂ) :
    ∃ (r' : ℕ) (W : Fin r' → X → ℂ), (∀ j, ∃ (t : Fin n → Fin (n + 1)) (i : Fin r),
      W j = fun x => v466343 t (U.p x) * V i x) ∧ ∀ x, v728589 W x = (1 + w142498 (U.p x)) ^ n * v728589 V x := by
  let e := Fintype.equivFin ((Fin n → Fin (n + 1)) × Fin r)
  refine ⟨_, fun j x => v466343 (e.symm j).1 (U.p x) * V (e.symm j).2 x, fun j => ⟨_, _, rfl⟩, fun x => ?_⟩
  simp only [w439130.w705092.v728589, w142498]
  calc ∑ j, ‖v466343 (e.symm j).1 (U.p x) * V (e.symm j).2 x‖ ^ 2
      = ∑ q : (Fin n → Fin (n + 1)) × Fin r, ‖v466343 q.1 (U.p x) * V q.2 x‖ ^ 2 :=
        e.symm.sum_comp fun q => ‖v466343 q.1 (U.p x) * V q.2 x‖ ^ 2
    _ = ∑ t : Fin n → Fin (n + 1), ∑ i, ‖v466343 t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp only [norm_mul, mul_pow]
    _ = (1 + w142498 (U.p x)) ^ n * ∑ i, ‖V i x‖ ^ 2 := by
        rw [← Finset.sum_mul_sum, w293163]

private lemma w641469 (hP : w558446) {U : w166840 X n} (hU : U.w169128) {φ : X → ℝ} {s k : ℝ}
    (hk : 0 < k) {σ : X → ℂ} (hσ : σ ∈ U.v832321 (k • s • φ)) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ f ∈ U.v179057 (s • φ + ((n : ℝ) + 1) • U.α), ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤
      (U.v296260 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))).toReal *
        v728589 W x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖σ x‖ ^ (2 / k) ≤ C * ((1 + w142498 (U.p x)) ^ n * v728589 W x) := by
  obtain ⟨w543603, -, w025914, w115763⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := hP n
  have hk' : 0 < 1 / k := by positivity
  have hC' : 0 < max w025914 1 := lt_max_of_lt_right one_pos
  have hK : 0 < max w025914 1 ^ (1 / k) := Real.rpow_pos_of_pos hC' _
  have w405181 : ∀ x, 0 ≤ v728589 W x := fun x => w635371 _
  have hsq : ∀ x, v728589 (fun _ : Unit => σ) x = ‖σ x‖ ^ 2 := by
    intro x; simp [w439130.w705092.v728589, w142498]
  have w167635 : ∀ x ∈ U.Ω, ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x)) ≤
      ENNReal.ofReal (max w025914 1 ^ (1 / k)) * U.v434556 (fun _ : Unit => σ) (1 / k) (n + 1) x := by
    intro x hx
    have hq : 0 < 1 + w142498 (U.p x) := by linarith [w635371 (U.p x)]
    unfold w166840.v434556
    rw [hsq]
    by_cases h0 : σ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hq _))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hb : 0 < ‖σ x‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hα : Real.exp (((n : ℝ) + 1) * U.α x) = (1 + w142498 (U.p x)) ^ (n + 1) := by
      unfold w166840.α
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hq]
    have w432456 : (‖σ x‖ ^ 2) ^ (1 / k) ≤ max w025914 1 ^ (1 / k) * Real.exp (s * φ x) := by
      have h1 : ‖σ x‖ ^ 2 ≤ max w025914 1 * Real.exp (k * (s * φ x)) := by
        have := w115763 x hx
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      calc (‖σ x‖ ^ 2) ^ (1 / k) ≤ (max w025914 1 * Real.exp (k * (s * φ x))) ^ (1 / k) :=
            Real.rpow_le_rpow hb.le h1 hk'.le
        _ = max w025914 1 ^ (1 / k) * Real.exp (s * φ x) := by
            rw [Real.mul_rpow hC'.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2
            field_simp
    have hsplit : Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x) =
        (Real.exp (s * φ x))⁻¹ * ((1 + w142498 (U.p x)) ^ (n + 1))⁻¹ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hsplit, Real.rpow_neg hb.le, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hr : 0 < (‖σ x‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
    rw [← div_eq_mul_inv, le_div_iff₀ hr]
    calc (Real.exp (s * φ x))⁻¹ * (‖σ x‖ ^ 2) ^ (1 / k) ≤
        (Real.exp (s * φ x))⁻¹ * (max w025914 1 ^ (1 / k) * Real.exp (s * φ x)) :=
          mul_le_mul_of_nonneg_left w432456 (by positivity)
      _ = max w025914 1 ^ (1 / k) := by field_simp
  refine ⟨max w025914 1 ^ (1 / k) * max C₀ 0, by positivity, fun x₀ hx₀ => ?_⟩
  by_cases h0 : σ x₀ = 0
  · rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [w635371 (U.p x₀)]) _) (w405181 x₀))
  obtain ⟨F, ⟨w134715, hF0, -⟩, w203289, -, w426999⟩ := hC₀ X U Unit (fun _ => σ) (1 / k) hU (fun _ => w543603) hk'.le
    x₀ hx₀ (by rw [hsq]; positivity)
  have hcmp : U.v296260 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max w025914 1 ^ (1 / k)) *
        U.v296260 (fun z => ‖F z‖ₑ ^ 2 * U.v434556 (fun _ : Unit => σ) (1 / k) (n + 1) z) := by
    unfold w166840.v296260
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (w167635 x x.2.1) bot_le
  rw [hsq] at w426999
  have hb : 0 < ‖σ x₀‖ ^ 2 := by positivity
  have w190203 : 0 ≤ 1 + w142498 (U.p x₀) := by linarith [w635371 (U.p x₀)]
  have hbound : U.v296260 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max w025914 1 ^ (1 / k) *
        (max C₀ 0 * (1 + w142498 (U.p x₀)) ^ n * (‖σ x₀‖ ^ 2) ^ (-(1 / k)))) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine hcmp.trans (mul_le_mul_of_nonneg_left (w426999.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le)
    gcongr
    exact le_max_left _ _
  have w252643 : F ∈ U.v179057 (s • φ + ((n : ℝ) + 1) • U.α) :=
    ⟨w134715, hF0, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have h1 := hW F w252643 x₀ hx₀
  rw [w203289, norm_one, one_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK.le (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg w190203 _)) (Real.rpow_nonneg hb.le _)))
      hbound) (w405181 x₀))
  have hr : 0 < (‖σ x₀‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
  have w462571 : ‖σ x₀‖ ^ (2 / k) = (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [w462571, Real.rpow_neg hb.le] at *
  rw [w462571]
  have h3 : 1 ≤ max w025914 1 ^ (1 / k) * max C₀ 0 * ((1 + w142498 (U.p x₀)) ^ n * v728589 W x₀) / (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [div_eq_mul_inv]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by ring
  exact (one_le_div hr).mp h3

theorem w459908 : w818742 := by
  intro hL hP hE n X _ U φ hU hφ
  have w248438 : U.w026923 U.α := (hL.w998366 n X U hU).2.2.2.2.2.2.1
  have w997227 : U.w021741 U.α := Submodule.subset_span w248438
  obtain ⟨E, c, w131366⟩ := hL.pointwise n X U (Fin 2) ![φ, U.α] hU (by
    intro i; fin_cases i
    · exact hφ
    · exact w997227)
  refine ⟨E, c + 2 * n + 1, fun s => ?_⟩
  have w304473 : s • φ + ((n : ℝ) + 1) • U.α ∈ Submodule.span ℝ (range ![φ, U.α]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have w425725 : U.w021741 (s • φ + ((n : ℝ) + 1) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ w997227)
  obtain ⟨⟨r, W', w194854, hW'⟩, -⟩ := hE n X U _ hU w425725
  set V : Fin r → X → ℂ := fun i x => MvPolynomial.eval (U.p x) U.Δ ^ E * W' i x with w885043
  have hV : ∀ i, V i ∈ U.v832321 (s • φ + ((n : ℝ) + 1) • U.α + (c : ℝ) • U.α) :=
    fun i => w131366 _ w304473 (W' i) (w194854 i)
  obtain ⟨r', W, w773271, w305860⟩ := w306273 U V
  refine ⟨r', W, fun j => ?_, fun k hk σ hσ => ?_⟩
  · obtain ⟨t, i, w253854⟩ := w773271 j
    obtain ⟨w593240, hV0, C, hC⟩ := hV i
    rw [w253854]
    refine ⟨w772980 (w010194 U t) w593240, fun x hx => by simp [hV0 x hx], max C 0, fun x hx => ?_⟩
    have h1 := w580011 t (U.p x)
    have h2 := hC x hx
    rw [← w411174 U x n] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [norm_mul, mul_pow]
    calc ‖v466343 t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2
        ≤ Real.exp (n * U.α x) * (max C 0 * Real.exp (s * φ x + ((n : ℝ) + 1) * U.α x + c * U.α x)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (sq_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (s * φ x + ((c + 2 * n + 1 : ℕ) : ℝ) * U.α x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  · obtain ⟨C, w819175, hC⟩ := w641469 hP hU hk hσ hW'
    refine ⟨C, fun x hx => ?_⟩
    have w211863 : v728589 V x = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) * v728589 W' x := by
      simp only [w439130.w705092.v728589, w142498, w885043, Finset.mul_sum, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring_nf
    calc ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E)
        ≤ C * ((1 + w142498 (U.p x)) ^ n * v728589 W' x) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) :=
          mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
      _ = C * v728589 W x := by rw [w305860, w211863]; ring

end w439130.w705092.v262492
