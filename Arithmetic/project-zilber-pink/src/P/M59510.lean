import P.M22530

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix Complex w581521 w581521.L Set
open w228282 (v708981)
variable {n : ℕ} {D : w194980 n} {y v : w295602 n ℝ} {s μ μ₀ : w295602 n ℂ} {a c c' : w427199 n ℝ} {ι : Type} (ρ : ι → w295602 n ℂ) {χ : w295602 n ℚ}

def w497977 : Subalgebra ℝ (ι → ℝ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, |f t| ≤ C * (1 + ‖ρ t‖) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => by
    rw [Pi.mul_apply, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t) (h' t) (abs_nonneg _) ((abs_nonneg _).trans (h t))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C + C', N + N', fun t => by
    have p : ∀ k, 1 ≤ (1 + ‖ρ t‖) ^ k := fun k => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    rw [pow_add, add_mul, ← mul_assoc, mul_left_comm C']
    exact (abs_add_le _ _).trans (add_le_add ((h t).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h t)) (p _)))
      ((h' t).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (h' t)) (p _))))⟩
  algebraMap_mem' x := ⟨|x|, 0, fun t => by simp⟩
theorem w720464 {f g : ι → ℝ} (h : g ∈ w497977 ρ) (e : ∀ t, |f t| ≤ g t) : f ∈ w497977 ρ :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans (h t))
theorem w864947 (x : ℝ) : (fun _ => x) ∈ w497977 ρ := (w497977 ρ).algebraMap_mem x
theorem w576113 {κ : Type} [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k, f k ∈ w497977 ρ) : (fun t => ∑ k, f k t) ∈ w497977 ρ :=
  Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
def w508730 : Subalgebra ℝ (ι → w427199 n ℝ) where
  carrier := {F | ∀ i j, (fun t => F t i j) ∈ w497977 ρ}
  mul_mem' h h' i j := w576113 ρ fun k => mul_mem (h i k) (h' k j)
  add_mem' h h' i j := add_mem (h i j) (h' i j)
  algebraMap_mem' _ _ _ := w864947 ρ _
theorem w952330 (A : w427199 n ℝ) : (fun _ => A) ∈ w508730 ρ := fun _ _ => w864947 ρ _
theorem w695203 {F : ι → w427199 n ℝ} (h : F ∈ w508730 ρ) (u v : w295602 n ℝ) : (fun t => u ⬝ᵥ F t *ᵥ v) ∈ w497977 ρ :=
  w576113 ρ fun i => mul_mem (w864947 ρ _) (w576113 ρ fun j => mul_mem (h i j) (w864947 ρ _))
theorem w745830 (f : ℂ →ₗ[ℝ] ℝ) (P : w427199 n ℂ) : (fun t => ad D.L ℝ (f ∘ (P *ᵥ ρ t))) ∈ w508730 ρ := fun i j =>
  let T := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ w447472 D.L ℝ ∘ₗ f.compLeft _ ∘ₗ P.mulVecLin.restrictScalars ℝ)
  ⟨‖T‖, 1, fun t => (T.le_opNorm (ρ t)).trans (mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _))⟩
theorem w845678 {x : ι → w295602 n ℝ} (h : (fun t => ad D.L ℝ (x t)) ∈ w508730 ρ) : (fun t => w485201 D (x t)) ∈ w508730 ρ ∧ (fun t => w485201 D (-x t)) ∈ w508730 ρ :=
  ⟨add_mem (add_mem (one_mem _) h) ((w508730 ρ).smul_mem (pow_mem h 2) _), by
    simp only [w485201, w846479]
    exact add_mem (add_mem (one_mem _) (neg_mem h)) ((w508730 ρ).smul_mem (pow_mem (neg_mem h) 2) _)⟩

def v674267 (D : w194980 n) (x : w295602 n ℝ) : w295602 n ℝ := v132881 D ℝ *ᵥ x - w731930 D ℝ x • v508012 ℝ D.w
def v385319 (D : w194980 n) (χ : w295602 n ℚ) (y x : w295602 n ℝ) : ℝ := -(v674267 D x ⬝ᵥ (w825663 D.L ℝ * w178655 D.L y) *ᵥ v674267 D x) + w731930 D ℝ x ^ 2 +
  v508012 ℝ χ ⬝ᵥ (ad D.L ℝ (w047994 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ w047994 D ℝ *ᵥ x + (w260135 D ℝ *ᵥ x) ⬝ᵥ w260135 D ℝ *ᵥ x
def w049370 (D : w194980 n) (χ : w295602 n ℚ) : w427199 n ℝ := w825663 D.L ℝ + v071449 D ℝ χ + (w260135 D ℝ)ᵀ * w260135 D ℝ
theorem w846344 (u z : w295602 n ℝ) : u ⬝ᵥ w049370 D χ *ᵥ z = u ⬝ᵥ w825663 D.L ℝ *ᵥ z - v508012 ℝ χ ⬝ᵥ ad D.L ℝ (w047994 D ℝ *ᵥ u) *ᵥ w047994 D ℝ *ᵥ z +
    (w260135 D ℝ *ᵥ u) ⬝ᵥ w260135 D ℝ *ᵥ z := by
  rw [w049370, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, w359377, ← mulVec_mulVec z, dotProduct_mulVec u _ᵀ, vecMul_transpose,
    sub_eq_add_neg]
section
variable (h : v229830 D y) (p : w704041 D y (v508012 ℝ χ))
include h p
theorem w155554 {x : w295602 n ℝ} (z : x ≠ 0) : 0 < v385319 D χ y x := by
  have a : v674267 D x ≠ 0 → v674267 D x ⬝ᵥ (w825663 D.L ℝ * w178655 D.L y) *ᵥ v674267 D x < 0 := fun c =>
    (h.2.1 _ (sub_mem (v674970 x) ((G D ℝ 0).smul_mem _ w579066))).2 c (by rw [← w172778]; exact w065835 (w851052 h) _)
  have b := p _ (v881710 x)
  rw [mulVec_mulVec] at b
  have a' : v674267 D x ⬝ᵥ (w825663 D.L ℝ * w178655 D.L y) *ᵥ v674267 D x ≤ 0 := (eq_or_ne (v674267 D x) 0).elim (fun e => by simp [e]) fun e => (a e).le
  have b' : 0 ≤ v508012 ℝ χ ⬝ᵥ (ad D.L ℝ (w047994 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ w047994 D ℝ *ᵥ x :=
    (eq_or_ne (w047994 D ℝ *ᵥ x) 0).elim (fun e => by simp [e, -mulVec_mulVec]) fun e => (b e).le
  have c' : 0 ≤ (w260135 D ℝ *ᵥ x) ⬝ᵥ w260135 D ℝ *ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have d := sq_nonneg (w731930 D ℝ x)
  refine not_le.1 fun q => z ?_
  rw [v385319] at q
  have e0 : v674267 D x = 0 := by_contra fun e => by linarith [a e]
  rw [v674267, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (show w731930 D ℝ x ^ 2 = 0 by linarith), zero_smul, sub_zero] at e0
  rw [← v989340 (D := D) x, e0, show w047994 D ℝ *ᵥ x = 0 from by_contra fun e => by linarith [b e],
    dotProduct_self_eq_zero.1 (show (w260135 D ℝ *ᵥ x) ⬝ᵥ w260135 D ℝ *ᵥ x = 0 by linarith), add_zero, add_zero]
theorem w790436 : ∃ ε > 0, ∀ x i, |x i| ≤ 1 + ε * v385319 D χ y x := by
  obtain ⟨ε, e, q⟩ := (isCompact_sphere (0 : w295602 n ℝ) 1).exists_forall_le' (f := v385319 D χ y) (a := 0)
    (Continuous.continuousOn (by unfold v385319 v674267 w731930; fun_prop)) fun x m => w155554 h p (by rintro rfl; simp at m)
  refine ⟨ε⁻¹, inv_pos.2 e, fun x i => (norm_le_pi_norm x i).trans ?_⟩
  obtain rfl | z := eq_or_ne x 0
  · simp [v385319, v674267, w731930]
  obtain ⟨t, u, m, p, rfl⟩ : ∃ t : ℝ, ∃ u : w295602 n ℝ, ‖u‖ = 1 ∧ 0 < t ∧ x = t • u :=
    ⟨‖x‖, ‖x‖⁻¹ • x, by simp [norm_smul, z], norm_pos_iff.2 z, (smul_inv_smul₀ (norm_ne_zero_iff.2 z) x).symm⟩
  have e1 : v674267 D (t • u) = t • v674267 D u := by simp only [v674267, w731930, mulVec_smul, smul_dotProduct, smul_sub, smul_assoc]
  have e2 : v385319 D χ y (t • u) = t ^ 2 * v385319 D χ y u := by
    simp only [v385319, e1, w731930, mulVec_smul, smul_dotProduct, dotProduct_smul, w758509, smul_mul_assoc, smul_mulVec, smul_eq_mul]; ring
  have := (one_le_inv_mul₀ e).2 (q u (by simpa using m))
  rw [e2, norm_smul, m, Real.norm_of_nonneg p.le, mul_left_comm]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
theorem w285941 : IsUnit (w049370 D χ).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (w049370 D χ).mulVecLin).2 fun z e => by_contra fun c => (w155554 h p c).ne' (by
  have f : ∀ u, _ = (0 : ℝ) := fun u => (w846344 u z).symm.trans (by rw [show w049370 D χ *ᵥ z = 0 from e, dotProduct_zero])
  have w450000 : ∀ u, w825663 D.L ℝ *ᵥ v132881 D ℝ *ᵥ u = w825663 D.L ℝ *ᵥ u := fun u => by
    conv_rhs => rw [← v989340 (D := D) u, mulVec_add, mulVec_add, w689942 (v881710 u), w689942 (w066881 u), add_zero, add_zero]
  have k : ∀ u, u ⬝ᵥ w825663 D.L ℝ *ᵥ z = 0 := fun u => by
    rw [w198395, ← w450000, w198395]; simpa [w899749 (v674970 u), w611040, -mulVec_mulVec] using f (v132881 D ℝ *ᵥ u)
  have t : w731930 D ℝ z = 0 := by rw [w284523, w198395 z, k, mul_zero]
  have m := w340815 h.1 (v881710 z)
  have f1 := f (ad D.L ℝ y *ᵥ w047994 D ℝ *ᵥ z)
  have f2 := f (w260135 D ℝ *ᵥ z)
  rw [k, (w452417 m).2.1, (w452417 m).2.2, w605519] at f1
  rw [k, (w730162 (w066881 z)).2.1, (w730162 (w066881 z)).2.2, w611040] at f2
  rw [v385319, v674267, t, zero_smul, sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, w198395, w450000, k]
  simp only [dotProduct_neg, zero_dotProduct, zero_mulVec, dotProduct_zero] at f1 f2
  linarith)))
end
theorem w223749 (h : v229830 D y) (hc : w954675 D.L c) (e : c * c' = 1) (w : c *ᵥ v508012 ℝ D.w = v508012 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, c *ᵥ s = s) :
    (∀ x, v385319 D χ (c *ᵥ y) (c *ᵥ x) = v385319 D χ y x) ∧ cᵀ * w049370 D χ * c = w049370 D χ := by
  have p : ∀ x, v132881 D ℝ *ᵥ c *ᵥ x = c *ᵥ v132881 D ℝ *ᵥ x ∧ w047994 D ℝ *ᵥ c *ᵥ x = c *ᵥ w047994 D ℝ *ᵥ x ∧ w260135 D ℝ *ᵥ c *ᵥ x = w260135 D ℝ *ᵥ x := fun x => by
    have := v584265 (w667625 hc w (v674970 x)) (w667625 hc w (v881710 x)) (w667625 hc w (w066881 x))
    rwa [← mulVec_add, ← mulVec_add, v989340, f _ (w066881 x)] at this
  have k : ∀ u v, (c *ᵥ u) ⬝ᵥ w825663 D.L ℝ *ᵥ c *ᵥ v = u ⬝ᵥ w825663 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hc.w825663 e]
  refine ⟨fun x => ?_, w307637 fun u z => ?_⟩
  · have t : w731930 D ℝ (c *ᵥ x) = w731930 D ℝ x := by rw [w284523, w284523, ← k x, w]
    have g : v674267 D (c *ᵥ x) = c *ᵥ v674267 D x := by rw [v674267, v674267, t, (p x).1, mulVec_sub, mulVec_smul, w]
    simp only [v385319, t, g, p, hc.w178655 e, ← mulVec_mulVec, ← hc.w059037, k, f _ (w154881 (v881710 x) (w340815 h.1 (v881710 x)))]
    rw [mulVec_mulVec _ c', mul_eq_one_comm.1 e,         one_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [w846344, p, k, ← hc.w059037, f _ (w154881 (v881710 u) (v881710 z))]
theorem v812463 (h : v229830 D y) (w573381 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : (-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (v132881 D ℂ *ᵥ w539019 D y v s) = y ∧
    ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (w047994 D ℂ *ᵥ w539019 D y v s) = v ∧ reLm ∘ (w260135 D ℂ *ᵥ w539019 D y v s) = reLm ∘ s := by
  obtain ⟨a, b, c⟩ := w175670 h w573381 hs
  rw [a, b, c, w867569, w867569]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [v337716, v508012]
theorem w006465 {y' : w295602 n ℝ} {s' : w295602 n ℂ} (h : v229830 D y) (h' : v229830 D y') (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) (b : w323984 D μ₀ a)
    (e : v708981 a *ᵥ w539019 D y 0 s = w539019 D y' 0 s') : (w485201 D (reLm ∘ s - reLm ∘ s') * a) *ᵥ v508012 ℝ D.w = v508012 ℝ D.w ∧
      (w485201 D (reLm ∘ s - reLm ∘ s') * a) *ᵥ y = y' := by
  rw [w072619 h hs, w072619 h' hs', m₀, m₀, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, ← w919851, w344000, w344000, w986581 b.2.2.1 hs] at e
  have m := sub_mem (w846690 reLm hs) (w846690 reLm hs')
  have m' := sub_mem (w846690 imLm hs) (w846690 imLm hs')
  have e1 : a *ᵥ v508012 ℝ D.w = v508012 ℝ D.w + (2 : ℝ) • (reLm ∘ s - reLm ∘ s') := funext fun i => by
    have := congrArg re (congrFun e i); simp [v337716] at this ⊢; linarith
  have e2 : a *ᵥ y = y' + (imLm ∘ s - imLm ∘ s') := funext fun i => by
    have := congrArg im (congrFun e i); simp [v337716] at this ⊢; linarith
  generalize reLm ∘ s - reLm ∘ s' = t, imLm ∘ s - imLm ∘ s' = u at *
  have w694113 := w954675.w059037 b.2.1 y (v508012 ℝ D.w)
  rw [e1, e2] at w694113
  simp only [w212288 (k := 0) h.1, w212288 (k := 0) h'.1, w212288 m', w512220, add_mulVec, mulVec_add, mulVec_smul, w612142 m' m, h'.2.2.2 t m] at w694113
  have w033666 : u = 0 := by simpa using w694113
  simp only [← mulVec_mulVec, e1, e2, w033666, w485201, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, mulVec_neg, w212288 m,
    w612142 m m, w605519 t y', h'.2.2.2 t m, mulVec_zero]
  constructor <;> module
theorem size (h₀ : μ₀ ∈ w715738 D) (q : μ ∈ v202846 D μ₀) :
    ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖v708981 a *ᵥ μ‖) ^ N := by
  obtain ⟨y₀, v₀, s₀, h, w573381, hs, rfl⟩ := h₀
  obtain ⟨y, m, v, b, s, d, rfl⟩ := (w176196 h w573381 hs).1 q
  have hy := w686899.v451400 m
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (w400953 (D := D) (y := y) fun u q => (hy.2.2.1.choose_spec u q).2)
  obtain ⟨ε, -, l⟩ := w790436 (χ := χ) hy p
  have u := w285941 (χ := χ) hy p
  let ρ := fun a : {a // w323984 D (w539019 D y₀ v₀ s₀) a} => v708981 a.1 *ᵥ w539019 D y v s
  have k : ∀ a, ∃ c c' : w427199 n ℝ, (∀ i j, |c' i j| ≤ 1 + ε * v385319 D χ ((-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (v132881 D ℂ *ᵥ ρ a)) (Pi.single j 1)) ∧
      c = (w049370 D χ)⁻¹ * (c'ᵀ * w049370 D χ) ∧ ∀ v' t, v' = ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (w047994 D ℂ *ᵥ ρ a) →
        t = reLm ∘ s - reLm ∘ (w260135 D ℂ *ᵥ ρ a) → a.1 = w485201 D v' * w485201 D (-t) * c * w485201 D (-v) ∧
          a.1⁻¹ = w485201 D v * c' * w485201 D t * w485201 D (-v') := fun a => by
    obtain ⟨y', m', v', b', s', d', e⟩ := (w176196 h w573381 hs).1 (w830728 a.2 q)
    obtain ⟨c0, c1, c2⟩ := v812463 (w686899.v451400 m') b' d'
    have A := w165106 (w992055 h w573381 hs (neg_mem b')) (w165106 a.2 (w992055 h w573381 hs b))
    have T := sub_mem (w846690 reLm d) (w846690 reLm d')
    have C := w165106 (w193516 h w573381 hs T) A
    obtain ⟨w, z⟩ := w006465 hy (w686899.v451400 m') d d' A (by
      rw [w203413, w203413, ← mulVec_mulVec, ← mulVec_mulVec, w665068 hy b d, e, w426179 (w686899.v451400 m') b' d'])
    generalize hc : w485201 D (reLm ∘ s - reLm ∘ s') * _ = c at C w z
    obtain ⟨c', w674330⟩ : ∃ c', c * c' = 1 := ⟨_, mul_nonsing_inv _ C.1.isUnit⟩
    obtain ⟨g1, g2⟩ := w223749 (χ := χ) hy C.2.1 w674330 w C.2.2.1
    simp only [ρ, e, c0, c1, c2]
    refine ⟨c, c', fun i j => ?_, ?_, ?_⟩
    · have := l (c' *ᵥ Pi.single j 1) i
      rwa [← g1, z, mulVec_mulVec, w674330, one_mulVec, mulVec_single_one] at this
    · rw [show c'ᵀ * w049370 D χ = w049370 D χ * c by
        conv_lhs => rw [← g2, ← mul_assoc, ← mul_assoc, ← transpose_mul, w674330, transpose_one, one_mul], nonsing_inv_mul_cancel_left _ _ u]
    rintro v' _ rfl rfl
    have w399631 := mul_eq_one_comm.1 w674330
    have w630743 := (w690027 b).2.1
    have w367541 := (w690027 b').2.1
    have w030712 := mul_eq_one_comm.1 (w690027 T).2.1
    subst hc
    generalize w485201 D v = X, w485201 D (-v) = X', w485201 D v' = Y, w485201 D (-v') = Y', w485201 D (-(_ - _)) = Z', w485201 D (_ - _) = Z at w399631 w630743 w367541 w030712 ⊢
    exact ⟨by linear_combination (norm := noncomm_ring) -(a.1 * w630743) - w367541 * a.1 * X * X' - Y * w030712 * Y' * a.1 * X * X',
      inv_eq_left_inv (by linear_combination (norm := noncomm_ring) X * w399631 * X' + w630743 - X * c' * Z * Y' * a.1 * w630743)⟩
  choose c c' w456038 w475049 w303567 using k
  have Y := w745830 (D := D) ρ (-imLm) (v132881 D ℂ)
  have V := w845678 ρ (w745830 (D := D) ρ ((2 : ℝ) • reLm) (w047994 D ℂ))
  have T := w845678 (D := D) ρ (x := fun a => reLm ∘ s - reLm ∘ (w260135 D ℂ *ᵥ ρ a)) (by
    simp only [w550753]; exact sub_mem (w952330 ρ _) (w745830 ρ _ _))
  have n1 : c' ∈ w508730 ρ := fun i j => w720464 ρ (add_mem (one_mem _) (mul_mem (w864947 ρ ε) (add_mem (add_mem (add_mem (neg_mem (w695203 ρ
    (mul_mem (w952330 ρ _) (add_mem (one_mem _) ((w508730 ρ).smul_mem (pow_mem Y 2) 2))) _ _)) (w864947 ρ _))
      (w695203 ρ (mul_mem (w952330 ρ _) Y) _ _)) (w864947 ρ _)))) fun a => w456038 a i j
  have w570428 : c ∈ w508730 ρ := (congrArg (· ∈ w508730 ρ) (funext w475049)).mpr
    (mul_mem (w952330 ρ _) (mul_mem (show (fun a => (c' a)ᵀ) ∈ w508730 ρ from fun i j => n1 j i) (w952330 ρ _)))
  have w074350 := (congrArg (· ∈ w508730 ρ) (funext fun a => (w303567 a _ _ rfl rfl).1)).mpr (mul_mem (mul_mem (mul_mem V.1 T.2) w570428) (w952330 ρ _))
  have w809400 := (congrArg (· ∈ w508730 ρ) (funext fun a => (w303567 a _ _ rfl rfl).2)).mpr (mul_mem (mul_mem (mul_mem (w952330 ρ _) n1) T.1) V.2)
  have w085426 : ∀ f ∈ w497977 ρ, (fun a => |f a|) ∈ w497977 ρ := fun f h => h.imp fun _ h => h.imp fun _ h a => (abs_abs _).trans_le (h a)
  obtain ⟨C, N, z⟩ := w576113 ρ fun p : Fin n × Fin n => add_mem (w085426 _ (w074350 p.1 p.2)) (w085426 _ (w809400 p.1 p.2))
  exact ⟨C, N, fun a m i j => (Finset.single_le_sum (f := fun p : Fin n × Fin n => |a p.1 p.2| + |a⁻¹ p.1 p.2|)
    (fun _ _ => by positivity) (Finset.mem_univ (i, j))).trans ((le_abs_self _).trans (z ⟨a, m⟩))⟩

def w455416 (D : w194980 n) (μ₀ : w295602 n ℂ) : Subgroup (w473129 n) where
  carrier := {γ | w323984 D μ₀ (w656176 ℝ γ)}
  mul_mem' a b := (congrArg (w323984 D μ₀) (w283727 _ _)).mpr (w165106 a b)
  one_mem' := (congrArg (w323984 D μ₀) w533388).mpr w069774
  inv_mem' a := (congrArg (w323984 D μ₀) (inv_eq_right_inv (w619373 _).1)).mp (v449048 a)
theorem w703085 {Γ : Subgroup (w473129 n)} : v724242 D μ₀ Γ ↔ Γ ≤ w455416 D μ₀ ∧ (Γ.subgroupOf (w455416 D μ₀)).FiniteIndex :=
  and_congr_right fun l => ⟨fun ⟨T, f, h⟩ => by
    have := (f.preimage (w455416 D μ₀).subtype_injective.injOn).to_subtype
    have : Finite (w455416 D μ₀ ⧸ Γ.subgroupOf (w455416 D μ₀)) := .of_surjective
      (fun t : (w455416 D μ₀).subtype ⁻¹' T => QuotientGroup.mk t.1) fun q => QuotientGroup.induction_on q fun γ => by
        obtain ⟨t, a, b⟩ := h γ γ.2
        exact ⟨⟨⟨t, by simpa using (w455416 D μ₀).mul_mem γ.2 ((w455416 D μ₀).inv_mem (l _ b))⟩, a⟩, QuotientGroup.eq.2 b⟩
    exact Subgroup.finiteIndex_of_finite_quotient,
  fun _ => ⟨range fun q : w455416 D μ₀ ⧸ Γ.subgroupOf (w455416 D μ₀) => q.out.1, finite_range _, fun γ m =>
    ⟨_, ⟨QuotientGroup.mk ⟨γ, m⟩, rfl⟩, (QuotientGroup.eq (s := Γ.subgroupOf (w455416 D μ₀))).1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, m⟩))⟩⟩⟩
theorem v905798 : w781405 := fun _ D μ₀ h₀ => by
  refine ⟨fun _ _ a b => ⟨w165106 a b, v449048 a⟩, fun μ q => ⟨fun s m => ?_, w253159 h₀ q, size h₀ q⟩, fun Γ Γ' a b => ?_⟩
  · obtain ⟨y₀, v₀, s₀, h, w573381, hs, rfl⟩ := h₀
    exact w596545 h w573381 hs m q
  obtain ⟨-, a⟩ := w703085.1 a
  obtain ⟨-, b⟩ := w703085.1 b
  refine ⟨(Γ.subgroupOf (w455416 D μ₀) ⊓ Γ'.subgroupOf (w455416 D μ₀)).normalCore.map (w455416 D μ₀).subtype, ?_,
    w703085.2 ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨γ, m, rfl⟩
    exact (Γ.subgroupOf (w455416 D μ₀) ⊓ Γ'.subgroupOf (w455416 D μ₀)).normalCore_le m
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (w455416 D μ₀).subtype_injective]
    infer_instance
  · rintro γ m _ ⟨s, q, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s q ⟨γ, m⟩, rfl⟩
end w175273.S
