module
public import P.M15839

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology w974276

private theorem w460150 {g : ℕ} (h : w574215 g → ℝ) :
    ∑ p : w574215 g, (if p.1.1 = p.1.2 then h p else 0) = ∑ i, h ⟨(i, i), le_rfl⟩ := by
  symm
  refine Fintype.sum_of_injective (fun i => (⟨(i, i), le_rfl⟩ : w574215 g)) ?_ _ _ ?_ ?_
  · intro i i' hii
    simpa using congrArg (fun p : w574215 g => p.1.1) hii
  · intro p hp
    rw [ite_eq_right_iff]
    intro he
    exact (hp ⟨p.1.1, Subtype.ext (Prod.ext rfl he)⟩).elim
  · intro i
    simp

private theorem w483997 {g : ℕ} {T : w574215 g → ℤ}
    (hT : w232899 T) {Z : Matrix (Fin g) (Fin g) ℝ} (w512847 : Z.PosSemidef) :
    0 ≤ ∑ p : w574215 g, (T p : ℝ) * Z p.1.1 p.1.2 := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp w512847
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r _ => ?_
  have := hT (v r)
  convert this using 2 with p
  ring

private theorem w655207 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hr : w700251 c τ)
    {T : w574215 g → ℤ} (hT : w232899 T) (j : Fin g) (hj : 1 ≤ T ⟨(j, j), le_rfl⟩) :
    c ^ 2 / 2 * (w051544 T : ℝ) + c / 2 * (τ j j).im ≤
      ∑ p : w574215 g, (T p : ℝ) * (τ p.1.1 p.1.2).im := by
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have w502759 : Y.IsSymm := hτ.1.map _
  set Z : Matrix (Fin g) (Fin g) ℝ := Y - c • Matrix.diagonal fun i => Y i i with w508491
  have w512847 : Z.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact w502759.sub ((Matrix.isSymm_diagonal _).smul c)
    · intro x
      have h := hr.2.2.1 x
      simp only [star_trivial, w508491, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg]
      convert h using 2
      simp only [dotProduct, hY, Matrix.map_apply, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  have hsplit : ∑ p : w574215 g, (T p : ℝ) * (τ p.1.1 p.1.2).im =
      ∑ p : w574215 g, (T p : ℝ) * Z p.1.1 p.1.2 +
        c * ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := by
    rw [← w460150 (fun p => (T p : ℝ) * Y p.1.1 p.1.1), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [w508491, hY, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.map_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdiag : ∀ i, (0 : ℝ) ≤ T ⟨(i, i), le_rfl⟩ := fun i => by
    exact_mod_cast w073613 hT i
  have w776505 : ∀ i, c ≤ Y i i := fun i => by simpa [hY] using hr.1 i
  have hsum : c / 2 * (w051544 T : ℝ) + 1 / 2 * Y j j ≤
      ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := by
    have h1 : ∀ i, c / 2 * (T ⟨(i, i), le_rfl⟩ : ℝ) + (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2 ≤
        (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := fun i => by
      nlinarith [mul_le_mul_of_nonneg_left (w776505 i) (hdiag i)]
    have h2 : (T ⟨(j, j), le_rfl⟩ : ℝ) * Y j j / 2 ≤
        ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2 :=
      Finset.single_le_sum (f := fun i => (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2)
        (fun i _ => div_nonneg (mul_nonneg (hdiag i) (hc.le.trans (w776505 i))) zero_le_two)
        (Finset.mem_univ j)
    have hj' : (1 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by exact_mod_cast hj
    have h3 : 1 / 2 * Y j j ≤ (T ⟨(j, j), le_rfl⟩ : ℝ) * Y j j / 2 := by
      nlinarith [hc.le.trans (w776505 j)]
    have w592256 : (w051544 T : ℝ) = ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) := by
      simp [w051544]
    calc c / 2 * (w051544 T : ℝ) + 1 / 2 * Y j j
        ≤ ∑ i, c / 2 * (T ⟨(i, i), le_rfl⟩ : ℝ) + ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2 := by
          rw [w592256, Finset.mul_sum]; linarith
      _ ≤ ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => h1 i
  have w574596 : (τ j j).im = Y j j := by simp [hY]
  rw [hsplit, w574596]
  have := w483997 hT w512847
  nlinarith [mul_le_mul_of_nonneg_left hsum hc.le]

private theorem w727715 {g : ℕ} (L : ℕ) (a : (w574215 g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : w574215 g → ℤ) :
    ‖w075646 L a τ T‖ =
      ‖a T‖ * Real.exp (-(2 * Real.pi * ∑ p : w574215 g, (T p : ℝ) * (τ p.1.1 p.1.2).im) /
        L) := by
  unfold w075646
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private theorem w208425 {g : ℕ} {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (hr : w700251 c τ) (j : Fin g) (hj : ∀ i, (τ i i).im ≤ (τ j j).im) :
    0 < (τ.map Complex.im).det ∧
      (τ.map Complex.im).det ≤ (g.factorial : ℝ) * ((τ j j).im / c) ^ g := by
  refine ⟨hτ.2.det_pos, ?_⟩
  have hb : ∀ i k, AbsoluteValue.abs ((τ.map Complex.im) i k) ≤ (τ j j).im / c := by
    intro i k
    rw [le_div_iff₀ hc, AbsoluteValue.abs_apply, Matrix.map_apply, mul_comm]
    exact (hr.2.1 i k).trans ((min_le_left _ _).trans (hj i))
  have h := Matrix.det_le hb
  rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at h
  exact (le_abs_self _).trans h

private theorem w804864 {g : ℕ} (s : ℝ) (T : w574215 g → ℤ) :
    ∑ p : w574215 g, (T p : ℝ) *
        ((Matrix.diagonal fun _ : Fin g => (s : ℂ) * I) p.1.1 p.1.2).im =
      s * w051544 T := by
  classical
  rw [w051544, Int.cast_sum, Finset.mul_sum]
  have h : ∀ p : w574215 g, (T p : ℝ) *
      ((Matrix.diagonal fun _ : Fin g => (s : ℂ) * I) p.1.1 p.1.2).im =
        if p.1.1 = p.1.2 then s * T p else 0 := by
    intro p
    by_cases hp : p.1.1 = p.1.2 <;> simp [hp, mul_comm]
  rw [Finset.sum_congr rfl (fun p _ => h p), ← Finset.sum_filter]
  refine Finset.sum_bij' (fun p _ => p.1.1) (fun i _ => ⟨(i, i), le_rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intros
    exact Finset.mem_univ _
  · intro i _
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Subtype.ext (Prod.ext rfl hp)
  · intro i _
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hp' : (⟨(p.1.1, p.1.1), le_rfl⟩ : w574215 g) = p := Subtype.ext (Prod.ext rfl hp)
    rw [hp']

private theorem w103736 {g L : ℕ} (hL : 0 < L) {c : ℝ} (hc : 0 < c)
    {a : (w574215 g → ℤ) → ℂ} (ha : ∀ T, a T ≠ 0 → w232899 T)
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (hF : ∀ τ, w137641 τ → HasSum (w075646 L a τ) (F τ))
    (h0 : ∀ j τ, w137641 τ → (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0) = 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hr : w700251 c τ) (j : Fin g) :
    ‖F τ‖ ≤ (∑' T, ‖a T‖ * Real.exp (-(Real.pi * c ^ 2 * w051544 T) / L)) *
      Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
  classical
  have w445726 : (0 : ℝ) < L := by exact_mod_cast hL
  set τ₀ : Matrix (Fin g) (Fin g) ℂ :=
    Matrix.diagonal fun _ => ((c ^ 2 / 2 : ℝ) : ℂ) * I with w794852
  have w242663 : w137641 τ₀ := by
    refine ⟨Matrix.diagonal_transpose _, ?_⟩
    have hd : τ₀.map Complex.im = Matrix.diagonal fun _ => c ^ 2 / 2 := by
      ext i k
      by_cases h : i = k
      · subst h
        simp only [τ₀, Matrix.map_apply, Matrix.diagonal_apply_eq, Complex.mul_I_im,
          Complex.ofReal_re]
      · simp [τ₀, h]
    rw [hd, Matrix.posDef_diagonal_iff]
    intro
    positivity
  set m : (w574215 g → ℤ) → ℝ :=
    fun T => ‖a T‖ * Real.exp (-(Real.pi * c ^ 2 * w051544 T) / L) with w358442
  have hm : Summable m := by
    have h1 : Summable fun T => ‖w075646 L a τ₀ T‖ :=
      summable_norm_iff.mpr (hF τ₀ w242663).summable
    refine h1.congr fun T => ?_
    rw [w727715, w794852, w804864]
    simp only [w358442]
    congr 2
    ring
  set E := Real.exp (-(Real.pi * c * (τ j j).im) / L) with w730890
  have hE : 0 ≤ E := (Real.exp_pos _).le
  set f := w075646 L a τ with w388461
  set f₀ : (w574215 g → ℤ) → ℂ := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then f T else 0
  set f₁ : (w574215 g → ℤ) → ℂ := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then 0 else f T
  have w044520 : Summable fun T => ‖f T‖ := summable_norm_iff.mpr (hF τ hτ).summable
  have hf₀ : Summable f₀ := Summable.of_norm_bounded w044520 fun T => by
    simp only [f₀]
    split_ifs <;> simp
  have hbound : ∀ T, ‖f₁ T‖ ≤ m T * E := by
    intro T
    simp only [f₁]
    split_ifs with hT
    · simp only [norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hE
    by_cases w404379 : a T = 0
    · simp only [w388461, w075646, w404379, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hE
    have hP := ha T w404379
    have w610183 : 1 ≤ T ⟨(j, j), le_rfl⟩ := by
      have := w073613 hP j
      omega
    have w592256 := w655207 hc hτ hr hP j w610183
    rw [w388461, w727715]
    simp only [w358442, w730890]
    rw [mul_assoc ‖a T‖, ← Real.exp_add]
    gcongr
    rw [← add_div, div_le_div_iff_of_pos_right w445726]
    nlinarith [mul_le_mul_of_nonneg_left w592256 Real.pi_pos.le]
  have w898798 : Summable fun T => ‖f₁ T‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hm.mul_right E)
  have hsplit : F τ = ∑' T, f₀ T + ∑' T, f₁ T := by
    refine (hF τ hτ).unique ?_
    convert hf₀.hasSum.add w898798.of_norm.hasSum using 1
    ext T
    simp only [f₀, f₁]
    split_ifs <;> simp [w388461]
  have hz : ∑' T, f₀ T = 0 := h0 j τ hτ
  rw [hsplit, hz, zero_add]
  calc ‖∑' T, f₁ T‖ ≤ ∑' T, ‖f₁ T‖ := norm_tsum_le_tsum_norm w898798
    _ ≤ ∑' T, m T * E := w898798.tsum_le_tsum hbound (hm.mul_right E)
    _ = (∑' T, m T) * E := tsum_mul_right

private theorem w112687 (hS : w414686) (hD : w889558)
    {g M L : ℕ} (hM : 0 < M) (hL : 0 < L) {ρ' ρ : ℝ} (hρ : ρ' ≤ ρ)
    (hN : w478860 g M L ρ') {k : ℕ} (hk : 1 ≤ k)
    {G : MvPolynomial (w935068 (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (w098135 (g + 1) M) k)
    (hE : ∀ (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
      (ζ : w935068 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      w751571 (g + 1) L (ρ * k) (fun τ => aeval (w923273 σ ζ τ) G))
    (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M) (ζ : w935068 (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) {a : (w574215 (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → w232899 T)
    (hF : ∀ τ, w137641 τ → HasSum (w075646 L a τ) (aeval (w923273 σ ζ τ) G))
    (j : Fin (g + 1)) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) :
    (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then w075646 L a τ T else 0) = 0 := by
  rw [tendsto_nhds_unique (w630615 hL ha hF hτ j)
    (w738901 hS hD hM hτ j σ ζ G)]
  have hH := hN k (w468228 j σ ζ G) hk (w073775 j σ ζ hG) ?_ (w774583 j τ)
    (w166554 j hτ)
  · rw [w787101] at hH
    exact hH
  · intro σ' ζ' hζ'
    obtain ⟨σ₁, ζ₁, hζ₁, w107972⟩ := w317569 j σ ζ hζ σ' ζ' hζ' G
    obtain ⟨a₁, ha₁, hF₁⟩ := hE σ₁ ζ₁ hζ₁
    obtain ⟨b, hb, hbF⟩ := w340473 (t := ρ * k) ha₁ hF₁ j
      (F' := fun τ' => aeval (w143567 j σ₁ ζ₁ τ') G) fun τ₁ hτ₁ =>
        tendsto_nhds_unique (w630615 hL (fun T h => (ha₁ T h).1) hF₁ hτ₁ j)
          (w738901 hS hD hM hτ₁ j σ₁ ζ₁ G)
    refine ⟨b, fun T hT => ⟨(hb T hT).1, le_trans ?_ (hb T hT).2⟩, fun τ' hτ' => ?_⟩
    · exact mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg k)
    · simpa only [w107972] using hbF τ' hτ'

theorem w765600 : w703923 := by
  classical
  intro hS hD _ g M L _ hM hL ρ' hN
  refine ⟨max ρ' 0, fun c hc k G hk hG hE ε hε => ?_⟩
  have hB : ∀ (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
      (ζ : w935068 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ B : ℝ, 0 ≤ B ∧
        ∀ τ, w137641 τ → w700251 c τ → ∀ j, (∀ i, (τ i i).im ≤ (τ j j).im) →
          ‖aeval (w923273 σ ζ τ) G‖ ≤ B * Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
    intro σ ζ hζ
    obtain ⟨a, ha, hF⟩ := hE σ ζ hζ
    exact ⟨_, tsum_nonneg fun T => by positivity, fun τ hτ hr j hj =>
      w103736 hL hc (fun T h => (ha T h).1) hF
        (fun j τ hτ => w112687 hS hD hM hL (le_max_left _ _) hN hk hG hE σ ζ hζ
          (fun T h => (ha T h).1) hF j hτ) hτ hr j⟩
  set N := 8 * M ^ 2 with w393059
  have w128625 : 0 < N := by positivity
  let S : Finset (w935068 (g + 1) M → ℂ) :=
    Fintype.piFinset fun _ => (Polynomial.nthRoots N (1 : ℂ)).toFinset
  let w439279 : (w935068 (g + 1) M ≃ w935068 (g + 1) M) →
      (w935068 (g + 1) M → ℂ) → ℝ := fun σ ζ =>
    if h : ∀ c, ζ c ^ N = 1 then Classical.choose (hB σ ζ h) else 0
  have w207255 : ∀ σ ζ, 0 ≤ w439279 σ ζ := by
    intro σ ζ
    simp only [w439279]
    split_ifs with h
    · exact (Classical.choose_spec (hB σ ζ h)).1
    · exact le_rfl
  set w139207 : ℝ := ∑ σ, ∑ ζ ∈ S, w439279 σ ζ with w536209
  have w354103 : 0 ≤ w139207 := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun ζ _ => w207255 σ ζ
  have w518445 : ∀ σ ζ, (∀ c, ζ c ^ N = 1) → w439279 σ ζ ≤ w139207 := by
    intro σ ζ hζ
    have hmem : ζ ∈ S := by
      simp only [S, Fintype.mem_piFinset, Multiset.mem_toFinset]
      exact fun c => (Polynomial.mem_nthRoots w128625).2 (hζ c)
    calc w439279 σ ζ ≤ ∑ ζ' ∈ S, w439279 σ ζ' :=
          Finset.single_le_sum (fun ζ' _ => w207255 σ ζ') hmem
      _ ≤ w139207 := Finset.single_le_sum (f := fun σ => ∑ ζ' ∈ S, w439279 σ ζ')
          (fun σ' _ => Finset.sum_nonneg fun ζ' _ => w207255 σ' ζ') (Finset.mem_univ σ)
  have hbound : ∀ (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
      (ζ : w935068 (g + 1) M → ℂ), (∀ c, ζ c ^ N = 1) →
        ∀ τ, w137641 τ → w700251 c τ → ∀ j, (∀ i, (τ i i).im ≤ (τ j j).im) →
          ‖aeval (w923273 σ ζ τ) G‖ ≤ w139207 * Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
    intro σ ζ hζ τ hτ hr j hj
    have hspec := Classical.choose_spec (hB σ ζ hζ)
    have w626147 : w439279 σ ζ = Classical.choose (hB σ ζ hζ) := by simp [w439279, hζ]
    calc ‖aeval (w923273 σ ζ τ) G‖ ≤ Classical.choose (hB σ ζ hζ) *
          Real.exp (-(Real.pi * c * (τ j j).im) / L) := hspec.2 τ hτ hr j hj
      _ ≤ w139207 * Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
          gcongr
          rw [← w626147]
          exact w518445 σ ζ hζ
  set A : ℝ := ((g + 1).factorial : ℝ) / c ^ (g + 1) with hA
  have w671926 : 0 < A := by positivity
  set s : ℝ := ((g + 1 : ℕ) : ℝ) * ((k : ℝ) / 4) with hs
  set b : ℝ := Real.pi * c / L with hb
  have w055743 : 0 < b := by positivity
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b w055743).const_mul
    (w139207 * A ^ ((k : ℝ) / 4))
  rw [mul_zero] at hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε))
  refine ⟨(g + 1 : ℝ) * max R₀ 1, fun σ ζ hζ τ hτ hr hR => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => (τ i i).im
  set t := (τ j j).im with ht
  have hsum : ∑ i, (τ i i).im ≤ (g + 1 : ℝ) * t := by
    calc ∑ i, (τ i i).im ≤ ∑ _i : Fin (g + 1), t := Finset.sum_le_sum fun i _ => hj i
      _ = (g + 1 : ℝ) * t := by simp
  have w733085 : max R₀ 1 ≤ t := by
    have hg : (0 : ℝ) < g + 1 := by positivity
    exact le_of_mul_le_mul_left (hR.trans hsum) hg
  have w846707 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans w733085)
  obtain ⟨w090100, w557112⟩ := w208425 hc hτ hr j hj
  have hdet' : (τ.map Complex.im).det ≤ A * t ^ (g + 1) :=
    w557112.trans (le_of_eq (by rw [hA, div_pow]; ring))
  have hnorm := hbound σ ζ hζ τ hτ hr j hj
  have w036682 := hR₀ t ((le_max_left _ _).trans w733085)
  unfold w596034
  calc ‖aeval (w923273 σ ζ τ) G‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)
      ≤ (w139207 * Real.exp (-(Real.pi * c * t) / L)) * (A * t ^ (g + 1)) ^ ((k : ℝ) / 4) := by
        gcongr
      _ = w139207 * A ^ ((k : ℝ) / 4) * (t ^ s * Real.exp (-b * t)) := by
        rw [Real.mul_rpow w671926.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul w846707.le]
        rw [hs, hb]
        have : -(Real.pi * c * t) / (L : ℝ) = -(Real.pi * c / L) * t := by ring
        rw [this]
        push_cast
        ring
      _ ≤ ε := w036682

end w439130.w611278
