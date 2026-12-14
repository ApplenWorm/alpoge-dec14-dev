import P.M96865

noncomputable section
namespace w439130.v262029.v819083.w891367
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w906888
open w351061 (ht)
open Fintype (card)
open scoped Pointwise

private theorem w060849 {E : Type} [Field E] [NumberField E] (x y : E) : ht (x * y) ≤ ht x + ht y := by
  simp only [w351061.ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private theorem w034531 {E : Type} [Field E] [NumberField E] : ht (1 : E) = 0 := by
  simp [w351061.ht, Height.logHeight₁_one]

private theorem w948771 {E : Type} [Field E] [NumberField E] : ht (0 : E) = 0 := by
  simp [w351061.ht, Height.logHeight₁_zero]

private theorem w324144 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w722057 (F : Type) [Field F] [NumberField F] : 0 ≤ w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold w697787
  positivity

private theorem w065770 (hC : w639177) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] (x : E) : ht (Algebra.trace F E x) ≤ finrank F E * (ht x + 1) := by
  let bs := Module.finBasis F E
  have : Nonempty (Fin (finrank F E)) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  have w592256 : Algebra.trace F E x = -(LinearMap.charpoly (Algebra.lmul F E x)).coeff (finrank F E - 1) := by
    rw [Algebra.trace_eq_matrix_trace bs, Matrix.trace_eq_neg_charpoly_coeff, Algebra.leftMulMatrix_apply,
      LinearMap.charpoly_toMatrix, Fintype.card_fin]
  rw [w592256, w351061.ht, Height.logHeight₁_neg, ← w351061.ht]
  exact hC F E x _

private theorem w047585 {E : Type} [Monoid E] [DecidableEq E] (S : Finset E) (P : ℕ → E → Prop)
    (h0 : P 0 1) (hs : ∀ m a x, P m a → x ∈ S → P (m + 1) (a * x)) : ∀ m, ∀ ω ∈ S ^ m, P m ω := by
  intro m
  induction m with
  | zero => intro ω hω; rw [pow_zero, Finset.mem_one] at hω; exact hω ▸ h0
  | succ m ih =>
    intro ω hω
    rw [pow_succ] at hω
    obtain ⟨a, ha, x, hx, rfl⟩ := Finset.mem_mul.1 hω
    exact hs m a x (ih a ha) hx

private theorem w219907 {E : Type} [Field E] [NumberField E] [DecidableEq E] (S : Finset E) (M H : ℝ)
    (hM : 0 ≤ M) (hS : ∀ x ∈ S, IsIntegral ℤ x ∧ (∀ τ : E →+* ℂ, ‖τ x‖ ≤ M) ∧ ht x ≤ H) (m : ℕ) :
    ∀ ω ∈ S ^ m, IsIntegral ℤ ω ∧ (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ M ^ m) ∧ ht ω ≤ m * H := by
  refine w047585 S (fun m ω => IsIntegral ℤ ω ∧ (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ M ^ m) ∧ ht ω ≤ m * H) ?_ ?_ m
  · exact ⟨isIntegral_one, fun τ => by simp, by simp [w034531]⟩
  · rintro m a x ⟨ha, w630299, w820797⟩ hx
    obtain ⟨hx1, hx2, hx3⟩ := hS x hx
    refine ⟨ha.mul hx1, fun τ => ?_, ?_⟩
    · rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (w630299 τ) (hx2 τ) (norm_nonneg _) (pow_nonneg hM _)
    · have := w060849 a x
      push_cast
      linarith

private theorem w457313 (N : ℕ) {h e : ℝ} (h1 : 1 ≤ h) (he : 0 ≤ e) :
    (N : ℝ) * ((N + 1) * (w529411 N h e + h) + 1) ≤ (N + 2) ^ 6 * (h + e) := by
  set n : ℝ := (N : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hA : n * (n + 1) * (n ^ 3 + 1) + (n * (n + 1) * n ^ 3 + n) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - (n * (n + 1) * (n ^ 3 + 1) + (n * (n + 1) * n ^ 3 + n)) =
        n ^ 6 + 10 * n ^ 5 + 58 * n ^ 4 + 160 * n ^ 3 + 239 * n ^ 2 + 190 * n + 64 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 10 * n ^ 5 + 58 * n ^ 4 + 160 * n ^ 3 + 239 * n ^ 2 + 190 * n + 64 by positivity]
  have hE : 2 * n * (n + 1) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - 2 * n * (n + 1) =
        n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 238 * n ^ 2 + 190 * n + 64 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 238 * n ^ 2 + 190 * n + 64 by positivity]
  have hC : 0 ≤ n * (n + 1) * n ^ 3 + n := by positivity
  have h0 : 0 ≤ h := by linarith
  simp only [w529411]
  nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hE he, mul_le_mul_of_nonneg_left h1 hC]

private theorem w422884 {N d : ℕ} (hd : d ≤ N) {h e : ℝ} (h1 : 1 ≤ h) (he : 0 ≤ e) :
    (d : ℝ) * ((2 * Real.exp (w529411 N h e)) ^ N * (2 * (2 * N * Real.exp (w529411 N h e)))) ≤
      Real.exp ((N + 2) ^ 6 * (h + e)) := by
  set B := w529411 N h e with hB
  set n : ℝ := (N : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hdn : (d : ℝ) ≤ n := Nat.cast_le.2 hd
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have en : n ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
  have w462571 : (2 * Real.exp B) ^ N ≤ Real.exp (n * (1 + B)) := by
    rw [Real.exp_nat_mul, Real.exp_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right e1 (Real.exp_pos B).le) N
  have h4 : 2 * (2 * n * Real.exp B) ≤ Real.exp (1 + 1 + n + B) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have hb := (Real.exp_pos B).le
    have := mul_le_mul e1 e1 (by norm_num) (by positivity)
    have := mul_le_mul this en hn (by positivity)
    nlinarith
  have w424931 : (d : ℝ) * ((2 * Real.exp B) ^ N * (2 * (2 * n * Real.exp B))) ≤
      Real.exp n * (Real.exp (n * (1 + B)) * Real.exp (1 + 1 + n + B)) :=
    mul_le_mul (hdn.trans en) (mul_le_mul w462571 h4 (by positivity) (by positivity)) (by positivity) (by positivity)
  refine w424931.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hA : (n + 1) * n ^ 3 + ((n + 1) * n ^ 3 + 3 * n + 2) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - ((n + 1) * n ^ 3 + ((n + 1) * n ^ 3 + 3 * n + 2)) =
        n ^ 6 + 12 * n ^ 5 + 58 * n ^ 4 + 158 * n ^ 3 + 240 * n ^ 2 + 189 * n + 62 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 12 * n ^ 5 + 58 * n ^ 4 + 158 * n ^ 3 + 240 * n ^ 2 + 189 * n + 62 by positivity]
  have hE : 2 * (n + 1) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - 2 * (n + 1) =
        n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 240 * n ^ 2 + 190 * n + 62 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 240 * n ^ 2 + 190 * n + 62 by positivity]
  have hC : 0 ≤ (n + 1) * n ^ 3 + 3 * n + 2 := by positivity
  have h0 : 0 ≤ h := by linarith
  simp only [hB, w529411]
  nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hE he, mul_le_mul_of_nonneg_left h1 hC]

theorem w258220 : w492471 := by
  intro w115381 w285490 w546358 w880721 w462405 F γ σ E _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ w741417 hW w795580 hcard hN h1 hy hz hq
  classical
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨D, hD0, w217055, w405316, w215061⟩ := w115381 F E N h y w795580 hcard h1 hy
  have he := w722057 F
  set B := w529411 N h (w697787 F) with hB
  have hB0 : 0 ≤ B := by
    have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have : 0 ≤ (N : ℝ) * h + N := by nlinarith
    simp only [hB, w529411]
    positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD0
  set d : E := algebraMap F E (D : F) with hd
  set Ω₀ : Finset E := insert 1 (y.image (d * ·)) ^ N with w685449
  set Ω : Finset E := Ω₀.image (· * d) with w976298
  have hM : (0 : ℝ) ≤ 2 * Real.exp B := by positivity
  have key : ∀ ω ∈ insert 0 Ω₀, IsIntegral ℤ ω ∧ (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ (2 * Real.exp B) ^ N) ∧
      ht ω ≤ N * (B + h) := by
    intro ω hω
    rcases Finset.mem_insert.1 hω with rfl | hω
    · refine ⟨isIntegral_zero, fun τ => ?_, ?_⟩
      · rw [map_zero, norm_zero]; positivity
      · rw [w948771]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    · refine w219907 _ _ _ hM (fun x hx => ?_) N ω hω
      rcases Finset.mem_insert.1 hx with rfl | hx
      · refine ⟨isIntegral_one, fun τ => ?_, ?_⟩
        · rw [map_one, norm_one]; linarith [Real.add_one_le_exp B]
        · rw [w034531]; linarith
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hi, hτ⟩ := w215061 u hu
        exact ⟨hi, hτ, (w060849 _ _).trans (by linarith [hy u hu])⟩
  have w143579 : d ∈ Algebra.adjoin F (y : Set E) := Subalgebra.algebraMap_mem _ _
  have w920223 : ∀ ω ∈ Ω, ω ∈ Algebra.adjoin F (y : Set E) := by
    intro ω' w399353
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 w399353
    refine Subalgebra.mul_mem _ ?_ w143579
    refine w047585 _ (fun _ ω => ω ∈ Algebra.adjoin F (y : Set E)) (Subalgebra.one_mem _) ?_ N ω hω
    intro m a x ha hx
    refine Subalgebra.mul_mem _ ha ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Subalgebra.one_mem _
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact Subalgebra.mul_mem _ w143579 (Algebra.subset_adjoin hu)
  have hle : Algebra.adjoin F (y : Set E) ≤ Algebra.adjoin F ((y.image (d * ·) : Finset E) : Set E) := by
    refine Algebra.adjoin_le fun x hx => ?_
    have hx' : x = algebraMap F E (D : F)⁻¹ * (d * x) := by
      rw [hd, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD', map_one, one_mul]
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  have w617939 : Subalgebra.toSubmodule (Algebra.adjoin F (y : Set E)) ≤ Submodule.span F (Ω : Set E) := by
    intro x hx
    have hx1 : (D : F)⁻¹ • x ∈ Submodule.span F (Ω₀ : Set E) :=
      w546358 F E _ N w795580 (hle (Subalgebra.smul_mem _ hx _))
    have w181343 : (Ω : Set E) = LinearMap.mulRight F d '' (Ω₀ : Set E) := by
      ext; simp [w976298]
    rw [w181343, Submodule.span_image]
    refine ⟨(D : F)⁻¹ • x, hx1, ?_⟩
    rw [LinearMap.mulRight_apply, Algebra.smul_def, mul_comm, ← mul_assoc, hd, ← map_mul, mul_inv_cancel₀ hD',
      map_one, one_mul]
  obtain ⟨w996693, w829616, w477261⟩ := w880721 F γ σ E s r 𝒮 c y z t₀ w741417 Ω hz w920223 w617939 hW.2.2.1
  have hrep : ∀ b, ∃ ω ∈ insert 0 Ω₀, ∃ b', ∀ k,
      ((w996693 b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k)) = Algebra.trace F E (ω * (d * z b' k)) := by
    intro b
    cases hb : w996693 b with
    | none => exact ⟨0, Finset.mem_insert_self _ _, b, fun k => by simp⟩
    | some p =>
      obtain ⟨ω, hω, w440596⟩ := Finset.mem_image.1 (w829616 b p hb)
      exact ⟨ω, Finset.mem_insert_of_mem hω, p.2, fun k => by simp [← w440596, mul_assoc]⟩
  choose ω hω b' hb' using hrep
  refine ⟨fun b k => (w996693 b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k), fun b k => ?_, w477261,
    fun t ϑ hreg b => ?_⟩
  · beta_reduce
    rw [hb' b k]
    obtain ⟨-, -, w252653⟩ := key (ω b) (hω b)
    have hx : ht (ω b * (d * z (b' b) k)) ≤ (N + 1) * (B + h) := by
      have := w060849 (ω b) (d * z (b' b) k)
      have := w060849 d (z (b' b) k)
      have := hy _ (hz (b' b) k)
      linarith
    have hx0 := w324144 (ω b * (d * z (b' b) k))
    calc ht (Algebra.trace F E (ω b * (d * z (b' b) k)))
        ≤ finrank F E * (ht (ω b * (d * z (b' b) k)) + 1) := w065770 w285490 _
      _ ≤ N * ((N + 1) * (B + h) + 1) :=
        mul_le_mul (Nat.cast_le.2 w795580) (by linarith) (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := w457313 N h1 he
  · obtain ⟨w200934, w732723, -⟩ := key (ω b) (hω b)
    have hP := w462405 F γ σ E s r n N 𝒮 ρ c B ((2 * Real.exp B) ^ N) y z q t₀ w741417 D (ω b) hW hN hz hq w217055 w215061 w200934 w732723
      t ϑ hreg (b' b)
    have w990265 : (fun k => (w996693 b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k)) =
        fun k => Algebra.trace F E (ω b * (d * z (b' b) k)) := funext (hb' b)
    beta_reduce
    rw [w990265]
    refine ⟨hP.1, fun I v hI w573381 l => ?_⟩
    obtain ⟨hf, hi⟩ := hP.2 I v hI w573381 l
    exact ⟨hf, fun w hw => (hi w hw).trans (w422884 w795580 h1 he)⟩

end w439130.v262029.v819083.w891367
