import P.M61363
import P.M04318

noncomputable section

open Matrix
open scoped ComplexOrder
open w439130.w772194.w438592.w265599.w655506

namespace w439130.w772194.w438592.w265599.w111524

open w439130.w772194

private lemma w245099 {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    ∃ F : Matrix (Fin n) (Fin n) ℂ, X = Fᴴ * F := by
  classical
  have hspec := hX.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin n) (Fin n) ℂ := (hX.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨diagonal (fun i => ((Real.sqrt (hX.1.eigenvalues i) : ℝ) : ℂ)) * star U, ?_⟩
  rw [conjTranspose_mul, diagonal_conjTranspose, star_eq_conjTranspose, conjTranspose_conjTranspose,
    ← star_eq_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc]
  congr 3
  funext i
  simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
  rfl

private lemma w151173 {N n : ℕ} (hG : w915377) (A : Matrix (Fin N) (Fin n) ℂ) :
    w455640 n (A * Aᴴ) = v376252 (N := N) (fun a l => A l a) := by
  have h1 := ((hG N n).1 (fun a l => A l a)).1
  have h2 : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖v015178 (fun a l => A l a) α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext i j
      simp [Matrix.mul_apply]
    have w159613 : v015178 (fun a l => A l a) α = (A.submatrix α id).det := by
      rw [v015178, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, w159613, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  unfold w455640
  simp_rw [h2]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [show ∑ α, ‖v015178 (fun a l => A l a) α‖ ^ 2 = w142498 (v015178 (fun a l => A l a)) from rfl, ← h1]
  field_simp

theorem w329276 {N n : ℕ} (hG : w915377) (U : Matrix (Fin N) (Fin n) ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    w455640 n (U * X * Uᴴ) = X.det.re * v376252 (N := N) (fun a l => U l a) := by
  obtain ⟨F, rfl⟩ := w245099 hX
  have h1 : U * (Fᴴ * F) * Uᴴ = (U * Fᴴ) * (U * Fᴴ)ᴴ := by
    simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, w151173 hG]
  have h3 := ((hG N n).1 (fun b l => U l b)).2.2 (F.map star)
  have h4 : (fun a l => (U * Fᴴ) l a) = fun a => ∑ b, F.map star a b • (fun l => U l b) := by
    ext a l
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have h5 : (F.map star).det = star F.det := by
    rw [show F.map star = Fᴴᵀ from by ext; rfl, det_transpose, det_conjTranspose]
  rw [h4, h3, h5, norm_star, det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma w587718 {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (w512847 : Z.PosSemidef) (hn : 0 < n) :
    Z.det.re ^ (1 / n : ℝ) ≤ Z.trace.re / n := by
  classical
  have w000881 := w512847.eigenvalues_nonneg
  have w557112 : Z.det.re = ∏ i, w512847.1.eigenvalues i := by
    rw [w512847.1.det_eq_prod_eigenvalues]
    norm_cast
  have w592256 : Z.trace.re = ∑ i, w512847.1.eigenvalues i := by
    rw [w512847.1.trace_eq_sum_eigenvalues]
    norm_cast
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have w805662 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 / n : ℝ)) w512847.1.eigenvalues
    (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => w000881 i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => w000881 i)] at w805662
  rw [w557112, w592256, Finset.sum_div]
  refine w805662.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma w981388 {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.PosDef) :
    ∃ F : Matrix (Fin n) (Fin n) ℂ, Fᴴ * Y * F = 1 := by
  classical
  have hspec := hY.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  obtain ⟨U, μ, w492985, hμ, hY'⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ), star U * U = 1 ∧
      (∀ k, 0 < μ k) ∧ Y = U * diagonal (fun k => (μ k : ℂ)) * star U :=
    ⟨_, _, Unitary.coe_star_mul_self _, hY.eigenvalues_pos, hspec⟩
  subst hY'
  refine ⟨U * diagonal (fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)), ?_⟩
  rw [conjTranspose_mul, diagonal_conjTranspose, ← star_eq_conjTranspose]
  have : diagonal (star fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)) * star U *
      (U * diagonal (fun k => (μ k : ℂ)) * star U) * (U * diagonal (fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ))) =
      diagonal (star fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)) * (star U * U) *
      diagonal (fun k => (μ k : ℂ)) * (star U * U) * diagonal (fun k => (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ)) := by
    simp only [Matrix.mul_assoc]
  rw [this, w492985, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  have hpos := hμ k
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  have hs : Real.sqrt (μ k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  set r := Real.sqrt (μ k) with hr
  have h : μ k = r * r := (Real.mul_self_sqrt hpos.le).symm
  rw [h]
  field_simp

theorem w513423 {n : ℕ} {ι : Type} (t : Finset ι) (w : ι → ℝ) (X : ι → Matrix (Fin n) (Fin n) ℂ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hX : ∀ i ∈ t, (X i).PosSemidef) {a : ℝ} (ha : 0 < a)
    (w913887 : ∀ i ∈ t, a < (X i).det.re) : a < (∑ i ∈ t, w i • X i).det.re := by
  classical
  obtain ⟨j, w268762, hj⟩ : ∃ j ∈ t, 0 < w j := by
    by_contra h
    push Not at h
    have : ∑ i ∈ t, w i ≤ 0 := Finset.sum_nonpos h
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := w913887 j w268762
    simpa [Matrix.det_isEmpty] using this
  have hpd : ∀ i ∈ t, (X i).PosDef := by
    intro i hi
    rw [(hX i hi).1.posDef_iff_eigenvalues_pos]
    intro k
    have w557112 := w913887 i hi
    rw [(hX i hi).1.det_eq_prod_eigenvalues] at w557112
    have w728137 : ∏ l, (hX i hi).1.eigenvalues l ≠ 0 := by
      have h2 : a < ∏ l, (hX i hi).1.eigenvalues l := by
        convert w557112 using 1
        norm_cast
      exact (ha.trans h2).ne'
    exact lt_of_le_of_ne ((hX i hi).eigenvalues_nonneg k)
      (Ne.symm (Finset.prod_ne_zero_iff.mp w728137 k (Finset.mem_univ _)))
  set Y := ∑ i ∈ t, w i • X i with w850221
  have hY : Y.PosDef := by
    have : Y = w j • X j + ∑ i ∈ t.erase j, w i • X i := (Finset.add_sum_erase t _ w268762).symm
    rw [this]
    exact (PosDef.smul (hpd j w268762) hj).add_posSemidef
      (posSemidef_sum _ fun i hi => (hX i (Finset.mem_of_mem_erase hi)).smul (hw i (Finset.mem_of_mem_erase hi)))
  obtain ⟨F, hF⟩ := w981388 hY
  set g : ℝ := Complex.normSq F.det with hg
  have w874786 : ∀ M : Matrix (Fin n) (Fin n) ℂ, (Fᴴ * M * F).det.re = g * M.det.re := by
    intro M
    have h : (starRingEnd ℂ) F.det * M.det * F.det = (g : ℂ) * M.det := by
      rw [hg, Complex.normSq_eq_conj_mul_self]
      ring
    rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, h, Complex.re_ofReal_mul]
  have w101366 : g * Y.det.re = 1 := by
    rw [← w874786 Y, hF, det_one, Complex.one_re]
  have hg0 : 0 < g := by
    rcases (Complex.normSq_nonneg F.det).lt_or_eq with h | h
    · exact h
    · have h0 : g = 0 := h.symm
      rw [h0, zero_mul] at w101366
      exact absurd w101366 zero_ne_one
  have w512847 : ∀ i ∈ t, (Fᴴ * X i * F).PosSemidef := fun i hi => (hX i hi).conjTranspose_mul_mul_same F
  have w986170 : ∑ i ∈ t, w i • (Fᴴ * X i * F) = 1 := by
    rw [← hF, w850221, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have w592256 : ∑ i ∈ t, w i * (Fᴴ * X i * F).trace.re = n := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.trace.re) w986170
    simp only [trace_sum, trace_smul, Complex.re_sum, trace_one, Fintype.card_fin] at this
    rw [Complex.natCast_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have w036682 : (g * a) ^ (1 / n : ℝ) < 1 := by
    calc (g * a) ^ (1 / n : ℝ) = ∑ i ∈ t, w i * (g * a) ^ (1 / n : ℝ) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ < ∑ i ∈ t, w i * (Fᴴ * X i * F).det.re ^ (1 / n : ℝ) := by
          refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j, w268762, ?_⟩
          · refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
            rw [w874786]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith [w913887 i hi]) (by positivity)
          · refine mul_lt_mul_of_pos_left ?_ hj
            rw [w874786]
            exact Real.rpow_lt_rpow (by positivity) (by nlinarith [w913887 j w268762]) (by positivity)
      _ ≤ ∑ i ∈ t, w i * ((Fᴴ * X i * F).trace.re / n) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (w587718 (w512847 i hi) hn) (hw i hi)
      _ = 1 := by
          simp_rw [mul_div_assoc']
          rw [← Finset.sum_div, w592256, div_self hnr.ne']
  have hga : g * a < 1 := by
    by_contra h
    push Not at h
    have := Real.one_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / n)
    linarith
  have : g * a < g * Y.det.re := by rw [w101366]; exact hga
  exact lt_of_mul_lt_mul_left this hg0.le

end w439130.w772194.w438592.w265599.w111524
