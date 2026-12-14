import Mathlib
import P.M49738
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type} [Fintype m] (l : ℝ →ₗ[ℚ] ℚ)
theorem w323329 (q : ℚ) (x : ℝ) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem w787095 (A : Matrix k m ℚ) (y : Matrix m n ℝ) : (w343542 A * y).map l = A * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, w343542, w323329]
theorem w052446 (y : Matrix k m ℝ) (A : Matrix m n ℚ) : (y * w343542 A).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, w343542, mul_comm (y _ _), w323329, mul_comm (l _)]
theorem w932100 (A : Matrix k m ℚ) (B : Matrix m n ℚ) : w343542 (A * B) = w343542 A * w343542 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem w243954 [Fintype n] (μ : Matrix m n ℝ) (A : Matrix m n ℚ) :
    ((w343542 (μ.map l))ᵀ * w343542 A).trace = l (μᵀ * w343542 A).trace := by
  have h1 : ∀ Z : Matrix n n ℚ, (w343542 Z).trace = (Z.trace : ℚ) := fun Z => by simp [trace, w343542]
  have h2 : ∀ Z : Matrix n n ℝ, l Z.trace = (Z.map l).trace := fun Z => by simp [trace]
  rw [h2, w052446, ← h1, w932100]
  rfl
theorem w458969 [Fintype n] (ν : Matrix m n ℚ →ₗ[ℚ] ℚ) : ∃ ν' : Matrix m n ℝ →ₗ[ℝ] ℝ, ∀ x, ν' (w343542 x) = ν x := by
  classical
  refine ⟨∑ i, ∑ j, (ν (single i j 1) : ℝ) • entryLinearMap ℝ ℝ i j, fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl
end
theorem w982241 (l : ℝ →ₗ[ℚ] ℚ) (b : w772616 g r ℚ) (y : w772616 g r ℝ) : (w601501 (w343542 b) y).map l = w601501 b (y.map l) := by
  have w513829 : Matrix.J (Fin g) ℝ = w343542 (Matrix.J (Fin g) ℚ) := by
    ext (i | i) (j | j) <;> simp [w343542, Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [w601501, Matrix.map_sub _ (map_sub l), w513829, w052446, w052446, show (w343542 b)ᵀ = w343542 bᵀ from rfl, ← w932100, w787095]
  rfl
theorem w573579 {R : Type} [Field R] (x y : w772616 g r R) : (w601501 x y)ᵀ = w601501 x y := by
  simp only [w601501, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

theorem w526045 : w265522 := by
  intro mean w764216 w039537 w009343 w499379 G g r d e _ _ h S Γ hc hconn X B y W 𝔫 hn
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hb := fun γ => w706163 (W.mem γ)
  let N : Submodule ℝ (w599178 r ℝ) := Submodule.span ℝ {A | (∃ x ∈ w821985 ℝ B, ∃ x' ∈ w821985 ℝ B, A = w601501 x x') ∨
    ∃ p ∈ S, ∃ q ∈ S, A = X.s₂ p.2.1 - X.s₂ q.2.1 ∨
      A = X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • w601501 (X.v p.2.1 - X.v q.2.1) y}
  have n1 : ∀ x ∈ w821985 ℝ B, ∀ x' ∈ w821985 ℝ B, w601501 x x' ∈ N := fun x hx x' hx' =>
    Submodule.subset_span (.inl ⟨x, hx, x', hx', rfl⟩)
  have w570428 : ∀ p ∈ S, ∀ q ∈ S, X.s₂ p.2.1 - X.s₂ q.2.1 ∈ N ∧
      X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • w601501 (X.v p.2.1 - X.v q.2.1) y ∈ N := fun p hp q hq =>
    ⟨Submodule.subset_span (.inr ⟨p, hp, q, hq, .inl rfl⟩), Submodule.subset_span (.inr ⟨p, hp, q, hq, .inr rfl⟩)⟩
  have w778281 : ∀ A ∈ N, Aᵀ = A := fun A hA => by
    refine Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap LinearMap.id)
      |>.2 ?_ hA
    rintro A (⟨x, -, x', -, rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    · exact w573579 x x'
    · exact (X.ran p hp).2.2.2.2.sub (X.ran q hq).2.2.2.2
    · exact ((X.ran p hp).2.2.2.1.sub (X.ran q hq).2.2.2.1).add (IsSymm.smul (w573579 _ _) _)
  have w074350 : ∀ γ, w343542 (X.c γ) + w601501 (w343542 (X.b γ)) y ∈ N := fun γ => by
    obtain ⟨h1, -, h2⟩ := X.law γ p0 hp0
    have h3 : X.s₁ (w177209 γ.1 p0.2.1) - _ + (2 : ℝ)⁻¹ • w601501 (X.v (w177209 γ.1 p0.2.1) - _) y ∈ N :=
      (w570428 _ (hc.w050415 γ.1 γ.2 p0 hp0) p0 hp0).2
    have h4 := w827902 W.w006465 γ _ (W.pt p0 hp0).1
    have h5 : w601501 (w154094 ℝ (X.π γ) * X.v p0.2.1) y = w601501 (X.v p0.2.1) y := by
      conv_lhs => rw [← W.inv γ, w541725]
    rw [Matrix.mul_sub, W.inv] at h4
    refine Set.mem_of_eq_of_mem ?_ (N.sub_mem h3 (N.smul_mem (2 : ℝ)⁻¹ (n1 _ (hb γ) _ h4)))
    rw [h1, h2]
    simp only [w968964, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h5 ⊢
    rw [h5]
    module
  have key : ∀ (l : w599178 r ℝ →ₗ[ℝ] ℝ) (μ : w772616 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ x' ∈ B, l (w343542 (w601501 x x')) = 0) →
      (∀ γ, l (w343542 (X.c γ)) = μ (X.b γ)) → ∀ A ∈ N, l A = 0 := fun l μ h1 h2 A hA => by
    obtain ⟨μ', hμ⟩ := w458969 μ
    have h3 : ∀ x ∈ w821985 ℝ B, ∀ x' ∈ w821985 ℝ B, l (w601501 x x') = 0 := fun x hx =>
      w133187 ⊥ (l ∘ₗ w176804 ℝ x) fun x' hx' => w133187 ⊥ (l ∘ₗ (w176804 ℝ).flip (w343542 x'))
        (fun z hz => (congrArg l (w816794 z x')).symm.trans (h1 z hz x' hx')) x hx
    obtain ⟨-, h4⟩ := w499379 G g r d e h S Γ hc hconn X B y W l (μ' + l ∘ₗ (w176804 ℝ).flip y) h3 fun γ => by
      rw [map_add, h2, ← hμ]
      rfl
    refine Submodule.span_le (p := LinearMap.ker l) |>.2 ?_ hA
    rintro A (⟨x, hx, x', hx', rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    exacts [h3 x hx x' hx', (h4 p hp q hq).1, (h4 p hp q hq).2]
  obtain ⟨L, hL⟩ := (w039537 _ _).2 N fun μ hμ l => key (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ (w343542 (μ.map l))ᵀ)
    (-(l ∘ₗ (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ μᵀ ∘ₗ (w176804 ℝ).flip y).restrictScalars ℚ ∘ₗ w007497 _ _))
    (fun x hx x' hx' => (w243954 l μ _).trans (by
      rw [w816794, hμ _ (n1 _ (w706163 hx) _ (w706163 hx')), map_zero, Rat.cast_zero]))
    fun γ => (w243954 l μ _).trans (congrArg _ (by
      have := hμ _ (w074350 γ)
      rw [Matrix.mul_add, trace_add] at this
      rw [eq_neg_of_add_eq_zero_left this, map_neg]
      rfl))
  obtain ⟨w702372, w308160⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have w190203 : ∀ A : w599178 r ℚ, (w343542 A).map w702372 = A := fun A => by
    ext i j
    have := w323329 w702372 (A i j) 1
    rwa [mul_one, w308160, mul_one] at this
  have hmem : ∀ A ∈ N, A.map w702372 ∈ L := fun A hA => ((w039537 _ _).1 L A).1 (hL ▸ hA) w702372
  have w217862 : ∀ γ : w467740 g, w343542 (w154094 ℚ γ) = w154094 ℝ γ := fun γ => by
    ext i j
    simp [w343542, w154094]
  have w573381 : ∀ γ, w154094 ℚ (X.π γ) * y.map w702372 = y.map w702372 := fun γ => by rw [← w787095, w217862, W.inv]
  have w809400 : ∀ γ, X.c γ + w601501 (X.b γ) (y.map w702372) ∈ L := fun γ => by
    have := hmem _ (w074350 γ)
    rwa [Matrix.map_add _ (map_add w702372), w190203, w982241] at this
  generalize y.map w702372 = v₁ at w573381 w809400
  have w888237 : ∀ x ∈ w821985 ℝ B, w601501 x (y - w343542 v₁) ∈ N := fun x hx => w540840 N _ fun l hl =>
    w884914 W.w561670 (l ∘ₗ (w176804 ℝ).flip (y - w343542 v₁)) 0 0 (fun γ => by
      have h1 := hl _ (N.sub_mem (w074350 γ) (hL ▸ w706163 (w809400 γ)))
      rw [w283705, w816794, add_sub_add_left_eq_sub, w968964, w968964, ← map_sub] at h1
      exact h1.trans (sub_zero 0).symm) x hx
  obtain ⟨Y, t1, t2, w823203⟩ := w009343 G g r d e h S Γ hc hconn X v₁
  have w059865 : Y.π = X.π := congrArg w949109.π t1
  have f670928 : Y.pr = X.pr := congrArg w949109.pr t1
  have w779527 : Y.b = X.b := funext fun γ => by rw [(w823203 γ).1, w573381, add_sub_cancel_right]
  have w382967 : ∀ γ, Y.c γ = X.c γ + w601501 (X.b γ) v₁ := fun γ => by
    have h1 : w601501 v₁ (X.b γ + v₁) = -w601501 (X.b γ) v₁ := by
      rw [w968964, map_add, ← w968964, ← w968964, w063415 v₁ (X.b γ), show w601501 v₁ v₁ = 0 from sub_self _, add_zero]
    rw [(w823203 γ).2, w573381, h1]
    module
  have w672845 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ w821985 ℝ B := fun p hp q hq => by
    have := (w821985 ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
    rwa [sub_sub_sub_cancel_right] at this
  have w344415 := (w764216 G d e h S Γ hc hconn g X.tow949109).2 𝔫 hn
  refine ⟨v₁, Y, L, ⟨t1, t2, w823203⟩, ⟨by rw [w059865, f670928]; exact hn, ⟨hn.sp, fun A hA => ?_, fun a ha x hx => ?_,
    fun x hx x' hx' => ?_⟩, ⟨Y.w692588, mean G d e h S Γ hc hconn g Y.tow949109, w059865 ▸ W.w006465,
    fun γ => ⟨w779527 ▸ W.mem γ, w382967 γ ▸ w809400 γ⟩, by rw [w059865, w779527]; exact W.w561670, fun l μ h1 h2 A hA => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ⟨fun x hx => ⟨f670928 ▸ (W.pt p hp).2 _ (w706163 hx), ?_⟩, fun a ha => ?_⟩⟩, w573381⟩
  · have := congrArg (fun Z => Z.map w702372) (w778281 _ (hL ▸ w706163 hA))
    exact (w190203 Aᵀ).symm.trans (this.trans (w190203 A))
  · obtain ⟨s, t, rfl, -⟩ := w344415 a ha
    rw [Matrix.sum_mul]
    refine B.sum_mem fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    exact B.smul_mem _ (B.sub_mem (W.w006465 γ x hx) hx)
  · have := hmem _ (n1 _ (w706163 hx) _ (w706163 hx'))
    rwa [← w816794, w190203] at this
  · obtain ⟨l', hl'⟩ := w458969 l
    have := key l' (-μ - l ∘ₗ (w176804 ℚ).flip v₁) (fun x hx x' hx' => by rw [hl', h1 x hx x' hx', Rat.cast_zero])
      (fun γ => by
        have h3 := h2 γ
        rw [w382967, w779527, map_add] at h3
        rw [hl']
        refine congrArg _ (show _ = -μ _ - l (w601501 _ _) by linarith)) _ (hL ▸ w706163 hA)
    rwa [hl', Rat.cast_eq_zero] at this
  · rw [hL, (t2 _).1, (t2 _).1, (t2 _).2.1, (t2 _).2.1, (t2 _).2.2, (t2 _).2.2, sub_sub_sub_cancel_right]
    refine ⟨w672845 p hp q hq, Set.mem_of_eq_of_mem ?_ (N.sub_mem (w570428 p hp q hq).2
      (N.smul_mem (2 : ℝ)⁻¹ (w888237 _ (w672845 p hp q hq)))), (w570428 p hp q hq).1⟩
    rw [w063415 (w343542 v₁), w063415 (w343542 v₁)]
    simp only [w968964, map_sub, LinearMap.sub_apply]
    module
  · rw [hL, (t2 _).1, w063415, ← sub_add_sub_cancel _ y, w968964, map_add]
    exact N.neg_mem (N.add_mem (n1 _ (w706163 hx) _ (W.pt p hp).1) (w888237 _ (w706163 hx)))
  · obtain ⟨s, t, rfl, -⟩ := w344415 a ha
    rw [(t2 _).1, show toR _ = w007497 _ _ _ from rfl, map_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun γ _ => ?_
    have h1 := (w821985 ℝ B).sub_mem (w827902 W.w006465 γ _ (W.pt p hp).1) (W.pt p hp).1
    rw [Matrix.mul_sub, W.inv, sub_sub_sub_cancel_right] at h1
    rw [show w007497 _ _ _ = w343542 _ from rfl, w088065, w388003, ← w747523 ℚ, w217862, w217862, w747523, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← w632769, w573381, sub_sub_sub_cancel_right]
    exact Submodule.smul_mem _ _ h1

end w228282.w468798
