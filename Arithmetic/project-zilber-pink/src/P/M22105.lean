import P.M38260
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w557516
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open w810138.w527224.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section w557745
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def w300739 (K : ℝ) (E : Module.End R (w662671 g R)) : Prop := ∀ μ y, w488775 μ y → w488775 (K * μ) (E y)
omit [NormOneClass R] in
theorem w300739.mono {K K' : ℝ} {E : Module.End R (w662671 g R)} (h : w300739 K E) (hK : K ≤ K') : w300739 K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem w300739.mul {K K' : ℝ} {E E' : Module.End R (w662671 g R)} (h : w300739 K E) (h' : w300739 K' E') : w300739 (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem w300739.add {K K' : ℝ} {E E' : Module.End R (w662671 g R)} (h : w300739 K E) (h' : w300739 K' E') : w300739 (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact w129098 (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem w300739.v121055 {K K' : ℝ} {E E' : Module.End R (w662671 g R)} (h : w300739 K E) (h' : w300739 K' E') : w300739 (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact w083196 (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem w300739.smul {K : ℝ} {E : Module.End R (w662671 g R)} (h : w300739 K E) (r : R) : w300739 (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem w175440 : w300739 1 (1 : Module.End R (w662671 g R)) := fun μ y hy => by rwa [one_mul]
theorem w938285 {a : ℝ} {x : v460876 g R} (h : w488775 a x) : w300739 (4 * Fintype.card (w613553 g × w613553 g) * a) (w387423 x x) :=
  fun μ y hy => w006661 (w083196 (w267958 (w874914 h) hy) (w267958 hy (w874914 h))) (le_of_eq (by ring))
end w557745

theorem w691778 {K : ℝ} {E : Module.End ℂ (w662671 g ℂ)} (h : w300739 K E) : w300739 ((K + 4) ^ 3) (w194828 E) := by
  have h0 : w300739 (K + 4) E := h.mono (by linarith)
  have h1 : w300739 (K + 4) (E - (2 * I) • 1) := (h.v121055 (w175440.smul _)).mono (by simp; norm_num)
  have h2 : w300739 (K + 4) (E - (4 * I) • 1) := (h.v121055 (w175440.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem w644060 {R : Type} [CommRing R] (a b : v460876 g R) :
    w387423 a a * w387423 b b - w387423 b b * w387423 a a = w387423 (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, w775884, w184190]
  noncomm_ring
theorem w014971 {R : Type} [CommRing R] (r : R) (a : v460876 g R) : w387423 (r • a) (r • a) = r • w387423 a a := by
  ext1 y
  simp only [LinearMap.smul_apply, w775884, w049285, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem w272236 (a : v460876 g ℝ) (y : w662671 g ℝ) : w387423 (toC a) (toC a) (y.map ofReal) = (w387423 a a y).map ofReal := by
  have h : (w411305 a).map ofReal = w411305 (toC a) := w248230 ofRealHom a
  have m : ∀ u v : w662671 g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [w775884, w775884, ← h, ← m, ← m]
  ext p q
  simp

def w119405 (τ : w300491 g) : v460876 g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem w664194 (τ : w300491 g) : w119405 τ * w119405 τ = -1 := by
  rw [w119405, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem w454261 {τ : w300491 g} (h : τ.IsSymm) : w238469 (w119405 τ) := by
  rw [w238469, w119405, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem w164294 (l1 : v804937) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    w119405 τ * toC (w040329 τ) - toC (w040329 τ) * w119405 τ = (2 * I) • (toC (w040329 τ) - w119405 τ) := by
  obtain ⟨-, w217862, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (w040329 τ) * fromRows τ (1 : w300491 g) = I • fromRows τ (1 : w300491 g) := (hc _).2 rfl
  have h2 : w119405 τ + I • 1 = fromRows τ (1 : w300491 g) * fromCols (0 : w300491 g) ((2 * I) • (1 : w300491 g)) := by
    rw [fromRows_mul_fromCols, w119405, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (w040329 τ) * (w119405 τ + I • 1) = I • (w119405 τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have w513829 : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (w040329 τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (w040329 τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (w040329 τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * w040329 τ = 0 from w217862)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← w513829]
    exact this
  have h5 : (w119405 τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * w119405 τ = 0 := w454261 hτ.1
  have w303204 : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (w040329 τ) = a at *
  generalize w119405 τ = b at *
  generalize J (Fin g) ℂ = w at *
  have w911673 : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, w911673, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have w376869 : b * a = I • (a - b) - 1 := by
    have w004267 := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, w303204,
      Matrix.one_mul] at w004267
    rw [w004267]
    module
  rw [w911673, w376869]
  module

def w673381 {m n : Type} (M : w541248 g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem w673381.mul {m n k : Type} [Fintype n] {M : w541248 g → Matrix m n ℂ} {N : w541248 g → Matrix n k ℂ} (h : w673381 M) (h' : w673381 N) :
    w673381 fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem w522454 : w673381 (sym : w541248 g → w300491 g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem w545629 : w673381 fun w : w541248 g => w411305 (w119405 (sym w)) := by
  have h : w673381 fun w : w541248 g => w119405 (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (w522454 i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem w673381.v791119 {y : w541248 g → w662671 g ℂ} (h : w673381 y) (r : ℂ) :
    w673381 fun w => (w387423 (w119405 (sym w)) (w119405 (sym w)) - r • 1 : Module.End ℂ (w662671 g ℂ)) (y w) :=
  fun p q => ((w545629.mul h p q).sub (h.mul w545629 p q)).sub ((h p q).const_mul r)

theorem w908166 : w467074 := by
  intro l1 w180622 _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := w180622 g
  set m : ℝ := (Fintype.card (w613553 g × w613553 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := w021302 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => w194828 (w387423 (w119405 (sym w)) (w119405 (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : w673381 fun _ : w541248 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.v791119 (4 * I)).v791119 (2 * I)
    exact fun p q => (w545629.mul h1 p q).sub (h1.mul w545629 p q)
  change (w387423 (w040329 (sym w)) (w040329 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → w488775 B (w040329 (sym w)) →
    _ ∧ (_ → w488775 _ ((w387423 (w040329 (sym w)) (w040329 (sym w)) ^ 2) y))
  have hτ : sym w ∈ w499241 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (w040329 τ) * toC (w040329 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := w644060 (w119405 τ) (toC (w040329 τ))
  rw [w164294 l1 hτ, w014971, w769228] at hb
  have hr := w272236 (w040329 τ)
  have w802905 : ∀ B, w488775 B (w040329 τ) → w300739 (4 * m * B) (w387423 (toC (w040329 τ)) (toC (w040329 τ))) := fun B h => w938285 (w914652.2 h)
  have w087246 := w851677 _ hsq
  have w105579 := w851677 _ (w664194 τ)
  have w538570 : ∀ B, w488775 B (w119405 τ) → w300739 (4 * m * B) (w387423 (w119405 τ) (w119405 τ)) := fun B h => w938285 h
  generalize w387423 (toC (w040329 τ)) (toC (w040329 τ)) = D at *
  generalize w387423 (w119405 τ) (w119405 τ) = E at *
  generalize w387423 (w040329 τ) (w040329 τ) = D₀ at *
  have w456038 := ops _ E D w087246 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have w475049 := ops _ D E w105579 (by rw [← hb]; noncomm_ring)
  have w303567 : w194828 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [w194828, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB w513829 => ?_⟩
  · have z : (0 : w662671 g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [w456038, Module.End.mul_apply, w303567, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have w347809 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have w195085 := (hE τ hτ).2.1 B (by linarith) w513829
  have w400296 : w488775 (2 * (C * B ^ 2)) (w119405 τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : w300491 g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (w136660 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [w195085 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have w774227 : w300739 K E := w538570 _ w400296
  have w647082 : w300739 K D := w802905 _ (w006661 w513829 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have w053404 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((w691778 w774227).mono (le_trans ?_ hK1)) μ _ (w914652.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right w053404 (by nlinarith)
  · have w179563 := ((w691778 w647082).mul ((w175440.smul r₀).add (w774227.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) w053404) hK1)
    have h1 := w179563 μ _ hF p q
    rw [← Module.End.mul_apply, ← w475049, w303567] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end w810138.w527224.w557516
