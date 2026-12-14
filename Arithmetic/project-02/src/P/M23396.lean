import P.M82706
import P.M03190

noncomputable section
namespace w439130.w893729.w052580
open scoped ENNReal NNReal

namespace w612365
variable {n m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞}

lemma w945009 : w181440 m N = ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, w857491 m N (γ k) := rfl

lemma w256434 (hm : 0 < m) (hN : w862952 m N) : 0 < w181440 m N := by
  obtain ⟨κ, hκ, hle⟩ := w246584 (w857491 m N) (w147775 m hN.continuous)
    (fun c hc => ENNReal.rpow_pos (hN.pos c hc) (hN.finite c).ne) (w679642 m hm N hN.smul)
  have key : κ ^ n / n.factorial ≤ w181440 m N := by
    rw [w945009]
    refine le_iInf₂ fun γ hγ => ?_
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ℝ≥0∞) ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
      have := w190343 (n := n) γ
      have e : (Matrix.of γ).det = 1 := hγ
      rw [e] at this; simpa using this
    calc κ ^ n = κ ^ n * 1 := (mul_one _).symm
      _ ≤ κ ^ n * (n.factorial * ∏ k, ‖γ k‖ₑ) := by gcongr
      _ = (∏ k, κ * ‖γ k‖ₑ) * n.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (∏ k, w857491 m N (γ k)) * n.factorial := by
          gcongr with k
          exact hle _
  exact lt_of_lt_of_le (ENNReal.div_pos (pow_ne_zero _ hκ.ne') (ENNReal.natCast_ne_top _)) key

lemma w597209 (hN : w862952 m N) : w181440 m N < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.det_one) ?_
  exact ENNReal.prod_lt_top fun k _ =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne

lemma w119686 (hm : 0 < m) (w239453 : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c)
    (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0) :
    w181440 m N * ‖γ.det‖ₑ ≤ ∏ k, w857491 m N (γ k) := by
  obtain _ | n := n
  · have h1 : w181440 m N = 1 := by
      rw [w945009]
      apply le_antisymm
      · exact (iInf₂_le (1 : Matrix (Fin 0) (Fin 0) ℂ) (by simp)).trans (by simp)
      · exact le_iInf₂ fun _ _ => by simp
    simp [h1]
  · let γ' := γ.updateRow 0 (γ.det⁻¹ • γ 0)
    have w557112 : γ'.det = 1 := by
      simp only [γ', Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hγ]
    have h1 : w181440 m N ≤ ∏ j, w857491 m N (γ' j) := iInf₂_le γ' w557112
    have h2 : ∏ j, w857491 m N (γ' j) = ‖γ.det⁻¹‖ₑ * ∏ j, w857491 m N (γ j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => w857491 m N (γ j))]
      have e0 : γ' 0 = γ.det⁻¹ • γ 0 := Matrix.updateRow_self
      have w410163 : ∀ j : Fin n, γ' j.succ = γ j.succ := fun j => Matrix.updateRow_ne (Fin.succ_ne_zero j)
      simp only [e0, w410163, w679642 m hm N w239453, mul_assoc]
    calc w181440 m N * ‖γ.det‖ₑ ≤ (‖γ.det⁻¹‖ₑ * ∏ j, w857491 m N (γ j)) * ‖γ.det‖ₑ := by
          gcongr; rw [← h2]; exact h1
      _ = ∏ j, w857491 m N (γ j) := by
          rw [mul_comm, ← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hγ, enorm_one, one_mul]

lemma w215877 (a : ℝ≥0) (ha : 0 < a) :
    w181440 m (fun c => (a : ℝ≥0∞) * N c) = (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * w181440 m N := by
  have w728137 : ∀ γ : Matrix (Fin n) (Fin n) ℂ, ∏ k, ((a : ℝ≥0∞) * N (γ k)) ^ (m / 2 : ℝ) =
      (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * ∏ k, N (γ k) ^ (m / 2 : ℝ) := by
    intro γ
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m / 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 2; ring
  have h0 : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (by simpa using ha) ENNReal.coe_ne_top).ne'
  have ht : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold w181440
  simp_rw [w728137, ENNReal.mul_iInf_of_ne h0 ht]

lemma w272061 (N' : (Fin n → ℂ) → ℝ≥0∞) : w181440 m N' ≤ w181440 m (fun c => N' (star c)) := by
  refine le_iInf₂ fun γ hγ => ?_
  refine (iInf₂_le (γ.map star) ?_).trans (le_of_eq ?_)
  · have h := RingHom.map_det (starRingEnd ℂ) γ
    rw [hγ, map_one] at h
    exact h.symm
  · rfl

lemma w266019 : w181440 m (fun c => N (star c)) = w181440 m N := by
  apply le_antisymm
  · have h := w272061 (m := m) (fun c => N (star c))
    simp only [star_star] at h
    exact h
  · exact w272061 N

lemma w564267 (hm : 0 < m) (hN : w862952 m N) (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0)
    (h1 : ∀ k, N (γ k) ≤ 1) : Real.log ‖γ.det‖ ≤ -Real.log (w181440 m N).toReal := by
  have hI0 := w256434 hm hN
  have w982066 := w597209 hN
  have h := (w119686 hm hN.smul γ hγ).trans
    (Finset.prod_le_one fun k _ => w516635 (h1 k))
  have hr : (w181440 m N).toReal * ‖γ.det‖ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_one] at this
  have w988636 : 0 < (w181440 m N).toReal := ENNReal.toReal_pos hI0.ne' w982066.ne
  have hd : 0 < ‖γ.det‖ := norm_pos_iff.2 hγ
  have := Real.log_nonpos (by positivity) hr
  rw [Real.log_mul w988636.ne' hd.ne'] at this
  linarith

lemma w253155 (hm : 0 < m) (hN : w862952 m N) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Fin n → Fin n → ℂ, (∀ k, N (x k) < 1) ∧
      Real.exp (-Real.log (w181440 m N).toReal - ε) < ‖(Matrix.of x).det‖ := by
  have hI0 := w256434 hm hN
  have w982066 := w597209 hN
  have w988636 : 0 < (w181440 m N).toReal := ENNReal.toReal_pos hI0.ne' w982066.ne
  have hc1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (ε / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have hc : w181440 m N < w181440 m N * ENNReal.ofReal (Real.exp (ε / 2)) := by
    calc w181440 m N = 1 * w181440 m N := (one_mul _).symm
      _ < ENNReal.ofReal (Real.exp (ε / 2)) * w181440 m N := ENNReal.mul_lt_mul_left hI0.ne' w982066.ne hc1
      _ = _ := mul_comm _ _
  obtain ⟨γ₀, w730233⟩ := iInf_lt_iff.1
    (show (⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, w857491 m N (γ k)) < _ from hc)
  obtain ⟨w557112, hP⟩ := iInf_lt_iff.1 w730233
  set P := ∏ k, w857491 m N (γ₀ k) with w799076
  have w908846 : ∀ k, 0 < w857491 m N (γ₀ k) := by
    intro k
    refine ENNReal.rpow_pos (hN.pos _ ?_) (hN.finite _).ne
    intro h
    have := Matrix.det_eq_zero_of_row_eq_zero (A := γ₀) k (fun j => by rw [show γ₀ k j = (γ₀ k) j from rfl, h]; rfl)
    rw [w557112] at this; exact one_ne_zero this
  have w497231 : ∀ k, w857491 m N (γ₀ k) < ⊤ := fun k =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne
  have w322612 : ∀ k, 0 < (w857491 m N (γ₀ k)).toReal := fun k => ENNReal.toReal_pos (w908846 k).ne' (w497231 k).ne
  have w462405 : P < ⊤ := ENNReal.prod_lt_top fun k _ => w497231 k
  have w895930 : P.toReal = ∏ k, (w857491 m N (γ₀ k)).toReal := ENNReal.toReal_prod _ _
  have w094430 : 0 < P.toReal := by rw [w895930]; exact Finset.prod_pos fun k _ => w322612 k
  have w341802 : P.toReal < (w181440 m N).toReal * Real.exp (ε / 2) := by
    have := (ENNReal.toReal_lt_toReal w462405.ne (ENNReal.mul_ne_top w982066.ne ENNReal.ofReal_ne_top)).2 hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  set θ := Real.exp (-(ε / (2 * (n + 1)))) with hθ
  have w965683 : 0 < θ := Real.exp_pos _
  have w663229 : θ < 1 := by
    have : 0 < ε / (2 * (n + 1)) := by positivity
    calc θ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have w602897 : Real.exp (-(ε / 2)) < θ ^ n := by
    rw [hθ, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.2
    have h2 : (n : ℝ) * (ε / (2 * (n + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let r : Fin n → ℝ := fun k => θ / (w857491 m N (γ₀ k)).toReal
  have hr0 : ∀ k, 0 < r k := fun k => div_pos w965683 (w322612 k)
  refine ⟨fun k => ((r k : ℝ) : ℂ) • γ₀ k, fun k => ?_, ?_⟩
  · have w683248 : w857491 m N (((r k : ℝ) : ℂ) • γ₀ k) = ENNReal.ofReal θ := by
      rw [w679642 m hm N hN.smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le,
        ← ENNReal.ofReal_toReal (w497231 k).ne, ← ENNReal.ofReal_mul (hr0 k).le]
      congr 1
      exact div_mul_cancel₀ θ (w322612 k).ne'
    rw [← w082909 m hm N, w683248]
    exact ENNReal.rpow_lt_one ((ENNReal.ofReal_lt_one).2 w663229) (by positivity)
  · have hdx : (Matrix.of fun k => ((r k : ℝ) : ℂ) • γ₀ k).det = (∏ k, ((r k : ℝ) : ℂ)) * γ₀.det := by
      rw [← Matrix.det_mul_column]
      rfl
    rw [hdx, w557112, mul_one, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (hr0 _).le]
    have w728137 : ∏ k, r k = θ ^ n / P.toReal := by
      simp only [r]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, w895930]
    rw [w728137, lt_div_iff₀ w094430, Real.exp_sub, Real.exp_neg, Real.exp_log w988636]
    have hA : (Real.exp ε)⁻¹ * Real.exp (ε / 2) = Real.exp (-(ε / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    calc (w181440 m N).toReal⁻¹ / Real.exp ε * P.toReal
        < (w181440 m N).toReal⁻¹ / Real.exp ε * ((w181440 m N).toReal * Real.exp (ε / 2)) := by
          gcongr
      _ = Real.exp (-(ε / 2)) := by
          have := w988636.ne'
          have := (Real.exp_pos ε).ne'
          rw [← hA]; field_simp
      _ < θ ^ n := w602897

end w612365

open w612365 in
theorem w612365 : w374559 := by
  intro m n N hm hN
  refine ⟨w256434 hm hN, w597209 hN, fun a ha => w215877 a ha, w266019,
    fun γ hγ h1 => w564267 hm hN γ hγ h1, ?_⟩
  intro L _ τ hi ε hε
  obtain ⟨x, w254376, hxd⟩ := w253155 hm hN ε hε
  have hU : IsOpen ((⋂ k, {x : Fin n → Fin n → ℂ | N (x k) < 1}) ∩
      {x | Real.exp (-Real.log (w181440 m N).toReal - ε) < ‖(Matrix.of x).det‖}) := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (hN.continuous.comp (continuous_apply k)) continuous_const
    · exact isOpen_lt continuous_const (continuous_norm.comp
        (Continuous.matrix_det (A := fun x : Fin n → Fin n → ℂ => Matrix.of x) continuous_id))
  obtain ⟨y, hy, hyU⟩ := (w992265 τ hi).exists_mem_open hU ⟨x, Set.mem_iInter.2 w254376, hxd⟩
  choose g hg using hy
  have w557112 : τ (Matrix.of g).det = (Matrix.of y).det := by
    rw [RingHom.map_det]; congr 1; ext k j; simp [hg]
  have hpos : 0 < ‖τ (Matrix.of g).det‖ := by rw [w557112]; exact (Real.exp_pos _).trans hyU.2
  refine ⟨Matrix.of g, ?_, fun k => ?_, ?_⟩
  · intro h; rw [h, map_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  · have e : (fun j => τ (Matrix.of g k j)) = y k := by funext j; simp [hg]
    rw [e]; exact (Set.mem_iInter.1 hyU.1 k).le
  · have := (Real.lt_log_iff_exp_lt hpos).2 (by rw [w557112]; exact hyU.2)
    linarith

end w439130.w893729.w052580
