import P.M07441

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138

namespace w152007
variable {g : ℕ}

def w932599 (v : w613553 g → ℝ) : Fin g → ℂ := fun i => (v (.inl i) : ℂ)
def w046811 (v : w613553 g → ℝ) : Fin g → ℂ := fun i => (v (.inr i) : ℂ)

theorem w872302 (τ : w300491 g) (v : w613553 g → ℝ) : w443008 τ v = w932599 v - τ *ᵥ w046811 v := by
  funext i
  simp [w443008, w932599, w046811, mulVec, dotProduct, fromCols, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]

theorem w253582 (τ : w300491 g) (v : w613553 g → ℝ) : v703851 τ v = w046811 v ⬝ᵥ w443008 τ v := rfl

theorem w807100 (τ : w300491 g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).re = (τ.map re *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

theorem w226941 (τ : w300491 g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).im = (τ.map im *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

theorem w267789 {τ : w300491 g} (h : τ ∈ w499241 g) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 h.2.det_pos.ne'

theorem w602947 {τ : w300491 g} (h : τ ∈ w499241 g) : Function.Surjective (w443008 τ) := by
  intro z
  let a : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun i => (z i).im)
  let b : Fin g → ℝ := fun i => (z i).re + (τ.map re *ᵥ a) i
  have ha : τ.map im *ᵥ a = -fun i => (z i).im := by
    simp only [a, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (w267789 h), one_mulVec]
  refine ⟨Sum.elim b a, ?_⟩
  funext i
  rw [w872302]
  have e : w046811 (Sum.elim b a) = fun j => (a j : ℂ) := rfl
  apply Complex.ext
  · rw [Pi.sub_apply, sub_re, e, w807100]
    simp [w932599, b]
  · rw [Pi.sub_apply, sub_im, e, w226941, ha]
    simp [w932599]

theorem w565318 (γ : v460876 g ℤ) (v : w613553 g → ℝ) :
    (fun i => ((toR (v886128 γ) *ᵥ v) i : ℂ)) = γ.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (v i : ℂ) := by
  funext i
  simp [toR, v886128, mulVec, dotProduct]

theorem w926789 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  simp [J, fromBlocks_map]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem w116190 (γ : w467740 g) {A B C D : w300491 g} (e : γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧ Dᵀ * B - Bᵀ * D = 0 := by
  have w217862 : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := SymplecticGroup.mem_iff'.1 γ.2
  have h := congrArg (Int.castRingHom ℂ).mapMatrix w217862
  simp only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [transpose_map, e, w926789, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; noncomm_ring
  · rw [← h2]; noncomm_ring
  · rw [← h3]; noncomm_ring
  · rw [← h4]; noncomm_ring

theorem w063791 (h2 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 γ.1 τ ∈ w499241 g := by
  rw [(h2 g).1]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1

theorem w785261 (h2 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : IsUnit (den γ.1 τ).det :=
  isUnit_iff_ne_zero.2 (((h2 g).2.1 γ).2 τ h).1

theorem v233583 (h2 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) :
    ((den γ.1 τ)⁻¹)ᵀ * fromCols (1 : w300491 g) (-τ) =
      fromCols (1 : w300491 g) (-v089970 γ.1 τ) * γ.1.map (Int.cast : ℤ → ℂ) := by
  have hd := w785261 h2 γ h
  have hs : (v089970 γ.1 τ)ᵀ = v089970 γ.1 τ := (w063791 h2 γ h).1
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : w300491 g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨e1, e2, w694113, w033666⟩ := w116190 γ e
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hact : v089970 γ.1 τ * den γ.1 τ = A * τ + B := by
    rw [v089970, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_mul_cancel_right _ _ hd]
  rw [e]
  generalize v089970 γ.1 τ = t at hs hact ⊢
  generalize den γ.1 τ = d at hd hden hact ⊢
  subst hden
  have hτ : τᵀ = τ := h.1
  have hdt : IsUnit (C * τ + D)ᵀ.det := by rwa [det_transpose]
  have w456038 : (C * τ + D)ᵀ * t = (A * τ + B)ᵀ := by rw [← hact, transpose_mul, hs]
  have w087246 : (C * τ + D)ᵀ * (A - t * C) = 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, w456038, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = 1 := by rw [e1, w694113]; simp
  have w105579 : (C * τ + D)ᵀ * (B - t * D) = -τ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, w456038, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = -τ := by rw [e2, w033666, hτ]; simp
  rw [fromCols_mul_fromBlocks, mul_fromCols, transpose_nonsing_inv]
  congr 1
  · rw [Matrix.mul_one, inv_eq_right_inv w087246]; noncomm_ring
  · rw [← w105579, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]; noncomm_ring

theorem w565659 (h2 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) (v : w613553 g → ℝ) :
    w275704 γ.1 τ (w443008 τ v) = w443008 (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ v) := by
  rw [w275704, w443008, w443008, mulVec_mulVec, v233583 h2 γ h, ← mulVec_mulVec, ← w565318]


theorem w232222 (x y : ℂ) : w221971 (x + y) = w221971 x * w221971 y := by
  rw [w221971, w221971, w221971, ← Complex.exp_add]; ring_nf

theorem w849857 : w221971 0 = 1 := by simp [w221971]

theorem w115535 (n : ℤ) : w221971 n = 1 := by
  rw [w221971]; convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

theorem w149672 (w : ℂ) : ‖w221971 w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [w221971, Complex.norm_exp]; congr 1; simp [mul_re]

theorem v370822 (m : ℕ) (f : w300491 g → (Fin g → ℂ) → ℂ) (τ : w300491 g) (v : w613553 g → ℝ) :
    f τ (w443008 τ v) = w957165 m f τ v * w221971 (m * v703851 τ v) := by
  rw [w957165, mul_assoc, ← w232222, neg_add_cancel, w849857, mul_one]

theorem w147722 (h2 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) (v : w613553 g → ℝ) :
    v703851 (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ v) =
      w443008 τ v ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ w443008 τ v + v703851 τ v := by
  have hd := w785261 h2 γ h
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : w300491 g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hA : w046811 (toR (v886128 γ.1) *ᵥ v) = C *ᵥ w932599 v + D *ᵥ w046811 v := by
    funext j
    have := congrFun (w565318 γ.1 v) (.inr j)
    rw [w046811, this, e, fromBlocks_mulVec]
    rfl
  have hz : C *ᵥ w932599 v + D *ᵥ w046811 v = C *ᵥ w443008 τ v + den γ.1 τ *ᵥ w046811 v := by
    rw [w872302, hden, mulVec_sub, add_mulVec, ← mulVec_mulVec]; abel
  rw [w253582, w253582, ← w565659 h2 γ h, w275704, hA, dotProduct_mulVec, vecMul_transpose, hz, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, add_dotProduct, e, toBlocks_fromBlocks₂₁,
    dotProduct_comm (((den γ.1 τ)⁻¹ * C) *ᵥ w443008 τ v)]

theorem w510954 (v : w613553 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    w046811 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = w046811 v - fun i => (a₀ i : ℂ) := by
  funext i; simp [w046811, sub_eq_add_neg]

theorem w268398 (v : w613553 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    w932599 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = w932599 v + fun i => (b₀ i : ℂ) := by
  funext i; simp [w932599]

theorem w237770 (τ : w300491 g) (v : w613553 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    w443008 τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) =
      w443008 τ v + τ *ᵥ (fun i => (a₀ i : ℂ)) + fun i => (b₀ i : ℂ) := by
  rw [w872302, w872302, w510954, w268398, mulVec_sub]; abel

theorem w613505 (l v : w613553 g → ℝ) : l ⬝ᵥ J (Fin g) ℝ *ᵥ v =
    -((fun i => l (.inl i)) ⬝ᵥ fun i => v (.inr i)) + (fun i => l (.inr i)) ⬝ᵥ fun i => v (.inl i) := by
  rw [J, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_def, Finset.sum_neg_distrib, neg_mulVec, one_mulVec]

theorem w669394 {τ : w300491 g} (hτ : τᵀ = τ) (m : ℕ) (v : w613553 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    -((m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a₀ i : ℂ)) + (2 : ℂ) • w443008 τ v))) +
      -((m : ℂ) * v703851 τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ))) =
    (m : ℂ) * (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) + -((m : ℂ) * v703851 τ v) +
      ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) := by
  have hs : (fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ w046811 v) = w046811 v ⬝ᵥ (τ *ᵥ fun i => (a₀ i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  have hj : (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) =
      -((fun i => (b₀ i : ℂ)) ⬝ᵥ w046811 v) - (fun i => (a₀ i : ℂ)) ⬝ᵥ w932599 v := by
    rw [w613505]; simp [dotProduct, w046811, w932599, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hn : ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) = (m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ fun i => (b₀ i : ℂ)) := by
    simp [dotProduct]
  rw [w253582, w253582, w872302, w872302, w510954, w268398, hj, hn]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (m : ℂ) * hs - (m : ℂ) * dotProduct_comm (w046811 v) (fun i => (b₀ i : ℂ))

theorem w632685 (m X Y F d : ℂ) : d * w221971 (m * X) * F * w221971 (-(m * (X + Y))) = d * (F * w221971 (-(m * Y))) := by
  rw [show -(m * (X + Y)) = -(m * X) + -(m * Y) by ring, w232222]
  have := w232222 (m * X) (-(m * X))
  rw [add_neg_cancel, w849857] at this
  linear_combination (-(d * F * w221971 (-(m * Y)))) * this

theorem w444918 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + Q = R + S + n) : w221971 P * F * w221971 Q = w221971 R * (F * w221971 S) := by
  have : w221971 P * w221971 Q = w221971 R * w221971 S := by rw [← w232222, ← w232222, h, w232222 (R + S), w115535, mul_one]
  linear_combination F * this

theorem w840413 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + -Q = R + -S + n) : w221971 R * F * w221971 Q = w221971 P * (F * w221971 S) := by
  have : w221971 R * w221971 Q = w221971 P * w221971 S := by
    rw [← w232222, ← w232222, show P + S = R + Q + n by linear_combination h, w232222 (R + Q), w115535, mul_one]
  linear_combination F * this

theorem w898157 (τ : w300491 g) (v : w613553 g → ℝ) :
    (fun i => (w443008 τ v i).im) = -(τ.map im *ᵥ fun j => v (.inr j)) := by
  funext i
  rw [w872302, Pi.sub_apply, sub_im, show w046811 v = fun j => ((v (.inr j) : ℝ) : ℂ) from rfl, w226941]
  simp [w932599]

theorem w074578 (τ : w300491 g) (v : w613553 g → ℝ) : (v703851 τ v).im = (fun j => v (.inr j)) ⬝ᵥ fun i => (w443008 τ v i).im := by
  simp [w253582, w046811, dotProduct, Complex.im_sum]

theorem w583373 {τ : w300491 g} (h : τ ∈ w499241 g) (v : w613553 g → ℝ) :
    (fun i => (w443008 τ v i).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (fun i => (w443008 τ v i).im) = -(v703851 τ v).im := by
  rw [w074578, w898157, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (w267789 h), one_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_neg, dotProduct_comm, neg_neg]

theorem v511422 (h2 : v972529) (Γ : Subgroup (w467740 g)) (k m : ℕ) (f : w300491 g → (Fin g → ℂ) → ℂ) :
    w155963 Γ k m f ↔ DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ w499241 g} ∧ w658534 Γ k m (w957165 m f) := by
  constructor
  · intro hf
    refine ⟨hf.holo, fun γ hγ τ h v => ?_, fun τ h v l => ?_, fun γ c hc => ?_⟩
    · rw [w957165, w957165, ← w565659 h2 γ h, hf.inv γ hγ τ h, w147722 h2 γ h v, w632685]
    · obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀ : Fin g → ℤ, l = Sum.elim b₀ (-a₀) :=
        ⟨fun i => -l (.inr i), fun i => l (.inl i), by funext i; cases i <;> simp⟩
      rw [w957165, w957165, w237770, hf.w282760 τ h (w443008 τ v) a₀ b₀]
      exact w444918 _ _ (w669394 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hf.bdd γ c hc
      refine ⟨C, fun τ h hp v => ?_⟩
      have hb := hC τ h hp (w443008 (v089970 γ.1 τ) v)
      rw [w583373 (w063791 h2 γ h)] at hb
      rw [w957165, norm_mul, w149672]
      have e1 : (-((m : ℂ) * v703851 (v089970 γ.1 τ) v)).im = -(m * (v703851 (v089970 γ.1 τ) v).im) := by simp
      rw [e1]
      generalize (v703851 (v089970 γ.1 τ) v).im = R at hb ⊢
      calc _ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m * -R) *
            Real.exp (-2 * Real.pi * -(m * R)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = C * ‖(den γ.1 τ).det‖ ^ k := by
          rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi * m * -R + -2 * Real.pi * -(m * R) = 0 by ring,
            Real.exp_zero, mul_one]
  · rintro ⟨hh, hi, he, hb⟩
    refine ⟨hh, fun γ hγ τ h z => ?_, fun τ h z a₀ b₀ => ?_, fun γ c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := w602947 h z
      rw [w565659 h2 γ h v, v370822 m f (v089970 γ.1 τ) (toR (v886128 γ.1) *ᵥ v), hi γ hγ τ h v, v370822 m f τ v, w147722 h2 γ h v,
        mul_add, w232222]
      ring
    · obtain ⟨v, rfl⟩ := w602947 h z
      rw [← w237770 τ v a₀ b₀, v370822 m f τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)), he τ h v (Sum.elim b₀ (-a₀)),
        v370822 m f τ v]
      exact w840413 _ _ (w669394 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hb γ c hc
      refine ⟨C, fun τ h hp z => ?_⟩
      obtain ⟨v, rfl⟩ := w602947 (w063791 h2 γ h) z
      have w573381 := hC τ h hp v
      rw [w583373 (w063791 h2 γ h), v370822 m f (v089970 γ.1 τ) v, norm_mul, w149672]
      have e1 : ((m : ℂ) * v703851 (v089970 γ.1 τ) v).im = m * (v703851 (v089970 γ.1 τ) v).im := by simp
      rw [e1]
      generalize (v703851 (v089970 γ.1 τ) v).im = R
      refine (mul_le_mul_of_nonneg_right w573381 (Real.exp_pos _).le).trans_eq ?_
      congr 2; ring

end w152007

theorem w410360 (h2 : v972529) : w752158 := fun _ =>
  ⟨fun _ h => ⟨w152007.w602947 h, fun γ v => w152007.w565659 h2 γ h v⟩, fun Γ k m f => w152007.v511422 h2 Γ k m f⟩

end w228282.v542856
