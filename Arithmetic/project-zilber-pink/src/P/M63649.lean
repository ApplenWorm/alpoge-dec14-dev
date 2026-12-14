import Mathlib
import P.M52385
import P.M19542
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex
open scoped ComplexOrder

variable {g : ℕ}

private def w136368 (a : v460876 g ℂ) (τ : w300491 g) : w300491 g := a.toBlocks₁₁ * τ + a.toBlocks₁₂

private def v198511 (a : v460876 g ℂ) (τ : w300491 g) : w300491 g := a.toBlocks₂₁ * τ + a.toBlocks₂₂

private def w023744 (a : v460876 g ℂ) : Prop :=
  a ∈ symplecticGroup (Fin g) ℂ ∧ a.map (starRingEnd ℂ) = a

private theorem v690283 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

private theorem w018131 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {a : v460876 g R} (h : a ∈ symplecticGroup (Fin g) R) : a.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  have := congrArg (fun M => M.map f) h
  simpa [Matrix.map_mul, transpose_map, v690283] using this

private theorem w602278 {α : v460876 g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) :
    w023744 (α.map (Rat.cast : ℚ → ℂ)) := by
  refine ⟨w018131 (Rat.castHom ℂ) h, ?_⟩
  ext i j
  simp

private theorem w683820 (γ : w467740 g) : w023744 (γ.1.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨w018131 (Int.castRingHom ℂ) γ.2, ?_⟩
  ext i j
  simp

private theorem w021449 {R : Type} [CommRing R] {a : v460876 g R}
    (h : a ∈ symplecticGroup (Fin g) R) :
    a.toBlocks₂₁ᵀ * a.toBlocks₁₁ - a.toBlocks₁₁ᵀ * a.toBlocks₂₁ = 0 ∧
    a.toBlocks₂₁ᵀ * a.toBlocks₁₂ - a.toBlocks₁₁ᵀ * a.toBlocks₂₂ = -1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₁ - a.toBlocks₁₂ᵀ * a.toBlocks₂₁ = 1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₂ - a.toBlocks₁₂ᵀ * a.toBlocks₂₂ = 0 := by
  rw [SymplecticGroup.mem_iff'] at h
  rw [← fromBlocks_toBlocks a] at h
  simp only [fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, neg_mul,
    ← sub_eq_add_neg] at h
  exact h

private theorem w455303 {A B C D τ X : w300491 g} (h₁ : Cᵀ * A - Aᵀ * C = 0)
    (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1) (h₄ : Dᵀ * B - Bᵀ * D = 0) :
    (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) = τ - X := by
  have e : (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) =
      X * (Cᵀ * A - Aᵀ * C) * τ + X * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
        (Dᵀ * B - Bᵀ * D) := by noncomm_ring
  rw [e, h₁, h₂, h₃, h₄]
  noncomm_ring

private theorem w541275 {a : v460876 g ℂ} (ha : a ∈ symplecticGroup (Fin g) ℂ) {τ : w300491 g}
    (hτ : τ.IsSymm) : (v198511 a τ)ᵀ * w136368 a τ = (w136368 a τ)ᵀ * v198511 a τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := w021449 ha
  have e := w455303 (X := τ) (τ := τ) h₁ h₂ h₃ h₄
  rw [sub_self, sub_eq_zero] at e
  have hT : τᵀ = τ := hτ
  simp only [v198511, w136368, transpose_add, transpose_mul, hT]
  exact e

private theorem w739270 {m n : Type} {M : Matrix m n ℂ}
    (h : M.map (starRingEnd ℂ) = M) : Mᴴ = Mᵀ := by
  ext i j
  simpa using congrFun (congrFun h j) i

private theorem w276465 {a : v460876 g ℂ} (ha : w023744 a) (τ : w300491 g) :
    (v198511 a τ)ᴴ * w136368 a τ - (w136368 a τ)ᴴ * v198511 a τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := w021449 ha.1
  have hb : ∀ M : w300491 g, (M = a.toBlocks₁₁ ∨ M = a.toBlocks₁₂ ∨ M = a.toBlocks₂₁ ∨
      M = a.toBlocks₂₂) → Mᴴ = Mᵀ := by
    intro M hM
    apply w739270
    rcases hM with rfl | rfl | rfl | rfl <;> (conv_rhs => rw [← ha.2]) <;> rfl
  simp only [v198511, w136368, conjTranspose_add, conjTranspose_mul, hb _ (Or.inl rfl),
    hb _ (Or.inr (Or.inl rfl)), hb _ (Or.inr (Or.inr (Or.inl rfl))),
    hb _ (Or.inr (Or.inr (Or.inr rfl)))]
  exact w455303 h₁ h₂ h₃ h₄

private theorem w079158 {τ : w300491 g} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  have e : τ j i = τ i j := by simpa using congrFun (congrFun hτ i) j
  simp [conjTranspose_apply, e, Complex.ext_iff]
  ring

private theorem w073269 (Y : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    star (fun i => (x i : ℂ)) ⬝ᵥ (Y.map ofReal *ᵥ fun i => (x i : ℂ)) =
      ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec]

private theorem w991387 (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.IsHermitian)
    (v : Fin g → ℂ) : star v ⬝ᵥ (Y.map ofReal *ᵥ v) =
      (((fun i => (v i).re) ⬝ᵥ (Y *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (Y *ᵥ fun i => (v i).im) : ℝ) : ℂ) := by
  have hs : ∀ i j, Y i j = Y j i := fun i j => by simpa using congrFun (congrFun hY j) i
  apply Complex.ext
  · simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib]
  · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, mul_im, mul_re,
      conj_re, conj_im, ofReal_re, ofReal_im, RCLike.star_def, Complex.im_sum]
    simp only [Finset.sum_add_distrib, zero_mul, sub_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun x y => (v x).im * (Y x y * (v y).re)), add_neg_eq_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
    ring

private theorem w786236 {Y : Matrix (Fin g) (Fin g) ℝ} (h : (Y.map ofReal).PosDef) :
    Y.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simpa [conjTranspose_apply] using this
  · have hx' : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0; apply hx; ext i; simpa using congrFun h0 i
    have := h.dotProduct_mulVec_pos hx'
    rw [w073269] at this
    simpa using (Complex.zero_lt_real.mp this)

private theorem w665248 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    (Y.map ofReal).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (h.1.map _ fun r => by simp) fun v w573381 => ?_
  rw [w991387 Y h.1 v]
  have nonneg : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (h.dotProduct_mulVec_pos hx).le
  apply Complex.zero_lt_real.mpr
  by_cases ha : (fun i => (v i).re) = 0
  · have hb : (fun i => (v i).im) ≠ 0 := by
      intro hb; apply w573381; funext i
      exact Complex.ext (by simpa using congrFun ha i) (by simpa using congrFun hb i)
    have := h.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).re]
  · have := h.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).im]

private theorem w783316 {a : v460876 g ℂ} (ha : w023744 a) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    (v198511 a τ).det ≠ 0 := by
  intro h0
  obtain ⟨v, w573381, w975856⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hpos := (w665248 hτ.2).dotProduct_mulVec_pos w573381
  have e := w276465 ha τ
  rw [w079158 hτ.1] at e
  have h : star v ⬝ᵥ (((v198511 a τ)ᴴ * w136368 a τ - (w136368 a τ)ᴴ * v198511 a τ) *ᵥ v) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w975856, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, w975856, star_zero, zero_dotProduct]
  rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · simp [Complex.ext_iff] at h
  · exact hpos.ne' h

private theorem w393173 {a : v460876 g ℂ} (ha : w023744 a) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    w136368 a τ * (v198511 a τ)⁻¹ ∈ w499241 g := by
  set P := w136368 a τ with hP
  set M := v198511 a τ with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (w783316 ha hτ)
  have w432643 : M * M⁻¹ = 1 := mul_nonsing_inv M hu
  have hsym : (P * M⁻¹).IsSymm := by
    have e := w541275 ha.1 hτ.1
    show (P * M⁻¹)ᵀ = P * M⁻¹
    calc (P * M⁻¹)ᵀ = (M⁻¹)ᵀ * (Pᵀ * M) * M⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, w432643, mul_one]
      _ = (M⁻¹)ᵀ * (Mᵀ * P) * M⁻¹ := by rw [e]
      _ = (M * M⁻¹)ᵀ * P * M⁻¹ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P * M⁻¹ := by rw [w432643, transpose_one, Matrix.one_mul]
  refine ⟨hsym, w786236 ?_⟩
  have hIm : ((P * M⁻¹).map im).map ofReal = (M⁻¹)ᴴ * (τ.map im).map ofReal * M⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, w432643, conjTranspose_one]
    rw [← w079158 hsym, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← w079158 hτ.1, ← w276465 ha τ, conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hMM', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← hP, ← hM, w432643, Matrix.mul_one]
  rw [hIm]
  exact (w665248 hτ.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ hu)))

private theorem w045298 (b a : v460876 g ℂ) :
    (b * a).toBlocks₁₁ = b.toBlocks₁₁ * a.toBlocks₁₁ + b.toBlocks₁₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₁₂ = b.toBlocks₁₁ * a.toBlocks₁₂ + b.toBlocks₁₂ * a.toBlocks₂₂ ∧
    (b * a).toBlocks₂₁ = b.toBlocks₂₁ * a.toBlocks₁₁ + b.toBlocks₂₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₂₂ = b.toBlocks₂₁ * a.toBlocks₁₂ + b.toBlocks₂₂ * a.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type]

private theorem w927410 (b a : v460876 g ℂ) (τ : w300491 g) (hu : IsUnit (v198511 a τ).det) :
    w136368 (b * a) τ = w136368 b (w136368 a τ * (v198511 a τ)⁻¹) * v198511 a τ ∧
    v198511 (b * a) τ = v198511 b (w136368 a τ * (v198511 a τ)⁻¹) * v198511 a τ := by
  have h := nonsing_inv_mul (v198511 a τ) hu
  obtain ⟨w691820, e₁₂, w479570, w703152⟩ := w045298 b a
  simp only [w136368, v198511] at h ⊢
  rw [w691820, e₁₂, w479570, w703152]
  constructor <;>
  · simp only [add_mul, Matrix.mul_assoc, h, Matrix.mul_one]
    noncomm_ring

private theorem w329588 (b a : v460876 g ℂ) (τ : w300491 g) (hu : IsUnit (v198511 a τ).det) :
    w136368 (b * a) τ * (v198511 (b * a) τ)⁻¹ =
      w136368 b (w136368 a τ * (v198511 a τ)⁻¹) * (v198511 b (w136368 a τ * (v198511 a τ)⁻¹))⁻¹ := by
  obtain ⟨h₁, h₂⟩ := w927410 b a τ hu
  rw [h₁, h₂, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (v198511 a τ),
    mul_nonsing_inv _ hu, Matrix.one_mul]

private theorem w286499 (a : v460876 g ℂ) (τ : w300491 g) (hu : IsUnit (v198511 a τ).det) :
    fromRows (w136368 a τ * (v198511 a τ)⁻¹) (1 : w300491 g) = a * fromRows τ (1 : w300491 g) * (v198511 a τ)⁻¹ := by
  have e : a * fromRows τ (1 : w300491 g) = fromRows (w136368 a τ) (v198511 a τ) := by
    conv_lhs => rw [← fromBlocks_toBlocks a]
    rw [fromBlocks_mul_fromRows]
    simp [w136368, v198511]
  rw [e, fromRows_mul, mul_nonsing_inv _ hu]

private theorem w044783 (w831488 : v804937) {α : v460876 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {τ : w300491 g}
    (hτ : τ ∈ w499241 g) : w040329 (w913766 α τ) = toR α * w040329 τ * (toR α)⁻¹ := by
  set a := α.map (Rat.cast : ℚ → ℂ)
  have ha := w602278 hα
  have hu : IsUnit (v198511 a τ).det := isUnit_iff_ne_zero.mpr (w783316 ha hτ)
  have hτ' : w913766 α τ ∈ w499241 g := w393173 ha hτ
  have hR : toR α ∈ symplecticGroup (Fin g) ℝ := w018131 (Rat.castHom ℝ) hα
  have w390758 : (toR α).map ofReal = a := by ext i j; simp [toR, a]
  have hmul : ∀ M N : v460876 g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  have w698132 : ((toR α)⁻¹).map ofReal = a⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    rw [← w390758, ← hmul, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hR)]
    simp
  have w824370 : a⁻¹ * a = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det ha.1)
  have hcx : w408147 τ (w040329 τ) := (((w831488 g).1 τ hτ).2.2.2.2 (w040329 τ)).mpr rfl
  refine ((((w831488 g).1 _ hτ').2.2.2.2 _).mp ?_).symm
  show (toR α * w040329 τ * (toR α)⁻¹).map ofReal * fromRows (w913766 α τ) (1 : w300491 g) =
    I • fromRows (w913766 α τ) (1 : w300491 g)
  have w908846 : fromRows (w913766 α τ) (1 : w300491 g) = a * fromRows τ (1 : w300491 g) * (v198511 a τ)⁻¹ :=
    w286499 a τ hu
  rw [hmul, hmul, w390758, w698132, w908846]
  calc a * (w040329 τ).map ofReal * a⁻¹ * (a * fromRows τ (1 : w300491 g) * (v198511 a τ)⁻¹)
      = a * ((w040329 τ).map ofReal * fromRows τ (1 : w300491 g)) * (v198511 a τ)⁻¹ := by
        rw [show ∀ (X : v460876 g ℂ) (Ω : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) (N : w300491 g),
            a * X * a⁻¹ * (a * Ω * N) = a * X * (a⁻¹ * a) * Ω * N from
            fun X Ω N => by simp only [Matrix.mul_assoc], w824370, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = I • (a * fromRows τ (1 : w300491 g) * (v198511 a τ)⁻¹) := by
        rw [hcx, Matrix.mul_smul, Matrix.smul_mul]

private theorem w924394 {a : v460876 g ℂ} (ha : w023744 a) :
    ContinuousOn (fun τ => w136368 a τ * (v198511 a τ)⁻¹) (w499241 g) := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  · refine ContinuousAt.comp (continuousAt_matrix_inv _ ?_)
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (w783316 ha hτ)

theorem w465531 : v972529 := by
  intro g
  have w483360 : ∀ (α : v460876 g ℚ) (τ : w300491 g),
      w913766 α τ = w136368 (α.map (Rat.cast : ℚ → ℂ)) τ * (v198511 (α.map (Rat.cast : ℚ → ℂ)) τ)⁻¹ :=
    fun _ _ => rfl
  refine ⟨fun γ τ => ?_, fun γ => ?_, fun τ => ?_, fun α hα => ?_⟩
  · have e : (v886128 γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by
      ext i j
      simp [v886128]
    rw [w483360, e]
    rfl
  · refine ⟨w018131 (Int.castRingHom ℚ) γ.2, fun τ hτ => ?_⟩
    have w713276 : (den γ.1 τ).det ≠ 0 := w783316 (w683820 γ) hτ
    refine ⟨w713276, fun δ => ?_⟩
    have e : ((δ * γ).1).map (Int.cast : ℤ → ℂ) =
        δ.1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    exact (e ▸ (w927410 (δ.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) τ
      (isUnit_iff_ne_zero.mpr w713276)).2 :)
  · have e₁ : (1 : v460876 g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 := by
      rw [fromBlocks_one]
      simp
    have e₂ : (-1 : v460876 g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks (-1) 0 0 (-1) := by
      ext (i | i) (j | j) <;> simp [one_apply, apply_ite]
    have hneg : (-1 : w300491 g)⁻¹ = -1 := inv_eq_left_inv (by simp)
    refine ⟨?_, ?_⟩
    · rw [w483360, e₁]
      simp only [w136368, v198511, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, inv_one,
        Matrix.mul_one]
    · simp [w483360, e₂, w136368, v198511, hneg]
  · have ha := w602278 hα
    refine ⟨w924394 ha, fun τ hτ => ⟨w393173 ha hτ, w044783 w550940 hα hτ,
      fun β _ => ?_⟩⟩
    have e : (β * α).map (Rat.cast : ℚ → ℂ) = β.map (Rat.cast : ℚ → ℂ) * α.map (Rat.cast : ℚ → ℂ) :=
      Matrix.map_mul (f := Rat.castHom ℂ)
    rw [w483360, w483360 β, w483360 α, e]
    exact w329588 _ _ τ (isUnit_iff_ne_zero.mpr (w783316 ha hτ))

end w810138
