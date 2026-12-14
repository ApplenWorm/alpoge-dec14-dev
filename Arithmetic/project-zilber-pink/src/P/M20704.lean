import Mathlib
import P.M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.GL.w346867

noncomputable section

open Filter Topology w211692.F w211692.GL

theorem w605498 {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) (y : Fin n → ℚ) :
    ∑ j, y j * L (Pi.single j 1) = L y := by
  have hy : y = ∑ j, y j • (Pi.single j (1 : ℚ) : Fin n → ℚ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul]

theorem w763064 {n s' ℓ : ℕ} (μ : Fin n → ℚ) (κ : Fin n → Fin s' → ℚ) (κ' : Fin n → Fin ℓ → ℚ)
    (a : Fin s') (h1 : ∀ i, ∑ j, μ j * κ j i = if a = i then 1 else 0)
    (h2 : ∀ i, ∑ j, μ j * κ' j i = 0) (v : Fin s' → ℂ) (w : Fin ℓ → ℂ) :
    ∑ j, ((μ j : ℚ) : ℂ) * (∑ i, ((κ j i : ℚ) : ℂ) * v i + ∑ i, ((κ' j i : ℚ) : ℂ) * w i) = v a := by
  have e1 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ j i : ℚ) : ℂ) * v i) = (if a = i then 1 else 0) * v i := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * v i) (h1 i)
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
      Rat.cast_zero] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i) = 0 := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * w i) (h2 i)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, zero_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i))]
  simp_rw [e1, e2]
  simp

theorem w543767 : w211692.GL.w839776 := by
  intro n Λ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Λ
  let w038407 := Module.finBasis ℚ Λ
  let w188202 := Module.finBasis ℚ W
  let P := Λ.projectionOnto W hW
  let Q := W.projectionOnto Λ hW.symm
  let w528174 : Fin (Module.finrank ℚ Λ) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ w038407.repr.toLinearMap ∘ₗ P
  let w054641 : Fin (Module.finrank ℚ W) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ w188202.repr.toLinearMap ∘ₗ Q
  have hLμ : ∀ a i, w528174 i (w038407 a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [w528174, P, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have w048520 : ∀ a i, w528174 i (w188202 a : Fin n → ℚ) = 0 := by
    intro a i
    simp [w528174, P, Submodule.projectionOnto_apply_right]
  have w479560 : ∀ a i, w054641 i (w038407 a : Fin n → ℚ) = 0 := by
    intro a i
    simp [w054641, Q, Submodule.projectionOnto_apply_right]
  have w942993 : ∀ a i, w054641 i (w188202 a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [w054641, Q, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have w725445 : ∀ i, ∀ v ∈ Λ, w054641 i v = 0 := by
    intro i v w573381
    have : Q v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hW.symm).mpr w573381
    simp [w054641, this]
  have w554030 : ∀ x : Fin n → ℚ, x = ∑ i, w528174 i x • (w038407 i : Fin n → ℚ) + ∑ i, w054641 i x • (w188202 i : Fin n → ℚ) := by
    intro x
    have h1 := Submodule.projection_add_projection_eq_self hW x
    have hp : (P x : Fin n → ℚ) = ∑ i, w528174 i x • (w038407 i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (w038407.sum_repr (P x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    have hq : (Q x : Fin n → ℚ) = ∑ i, w054641 i x • (w188202 i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (w188202.sum_repr (Q x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    rw [← hp, ← hq]
    rw [Submodule.projection_apply, Submodule.projection_apply] at h1
    exact h1.symm
  refine ⟨Module.finrank ℚ Λ, Module.finrank ℚ W, fun i => (w038407 i : Fin n → ℚ),
    fun i => (w188202 i : Fin n → ℚ), fun j i => w528174 i (Pi.single j 1), fun j i => w054641 i (Pi.single j 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hW
    simpa using this
  · exact w038407.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (w038407 i).2
    · intro v w573381
      have := w038407.sum_repr ⟨v, w573381⟩
      have h2 : v = ∑ i, w038407.repr ⟨v, w573381⟩ i • (w038407 i : Fin n → ℚ) := by
        have h3 := congrArg Subtype.val this
        rw [Submodule.coe_sum] at h3
        simp only [Submodule.coe_smul] at h3
        exact h3.symm
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro j
    exact w554030 _
  · intro j
    constructor
    · intro h
      funext i
      exact w725445 i _ h
    · intro h
      rw [w554030 (Pi.single j 1)]
      have h0 : ∀ i, w054641 i (Pi.single j 1) = 0 := fun i => congrFun h i
      simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w038407 i).2
  · intro x hx
    funext a
    have := w725445 a _ hx
    rw [map_sum] at this
    simpa [map_smul, w942993] using this
  · intro u w186285 w253444 heq
    have hz := fun j => congrFun heq j
    simp only at hz
    have w593734 : ∀ a (w186285 : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((w038407 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((w528174 i (Pi.single j 1) : ℚ) : ℂ) * (u i + w186285.1 i) +
          ∑ i, ((w054641 i (Pi.single j 1) : ℚ) : ℂ) * w186285.2 i) = u a + w186285.1 a := by
      intro a w186285
      refine w763064 _ _ _ a (fun i => ?_) (fun i => ?_) (fun i => u i + w186285.1 i) w186285.2
      · rw [w605498, hLμ]
      · rw [w605498, w479560]
    have w362322 : ∀ a (w186285 : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((w188202 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((w528174 i (Pi.single j 1) : ℚ) : ℂ) * (u i + w186285.1 i) +
          ∑ i, ((w054641 i (Pi.single j 1) : ℚ) : ℂ) * w186285.2 i) = w186285.2 a := by
      intro a w186285
      simp_rw [add_comm (∑ i, ((w528174 i (Pi.single _ 1) : ℚ) : ℂ) * (u i + w186285.1 i))]
      refine w763064 _ _ _ a (fun i => ?_) (fun i => ?_) w186285.2 (fun i => u i + w186285.1 i)
      · rw [w605498, w942993]
      · rw [w605498, w048520]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · have := w593734 a w186285
      rw [show (∑ j, (((w038407 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((w528174 i (Pi.single j 1) : ℚ) : ℂ) * (u i + w186285.1 i) +
          ∑ i, ((w054641 i (Pi.single j 1) : ℚ) : ℂ) * w186285.2 i)) =
          ∑ j, (((w038407 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((w528174 i (Pi.single j 1) : ℚ) : ℂ) * (u i + w253444.1 i) +
          ∑ i, ((w054641 i (Pi.single j 1) : ℚ) : ℂ) * w253444.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], w593734 a w253444] at this
      exact (add_left_cancel this).symm
    · have := w362322 a w186285
      rw [show (∑ j, (((w188202 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((w528174 i (Pi.single j 1) : ℚ) : ℂ) * (u i + w186285.1 i) +
          ∑ i, ((w054641 i (Pi.single j 1) : ℚ) : ℂ) * w186285.2 i)) =
          ∑ j, (((w188202 a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((w528174 i (Pi.single j 1) : ℚ) : ℂ) * (u i + w253444.1 i) +
          ∑ i, ((w054641 i (Pi.single j 1) : ℚ) : ℂ) * w253444.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], w362322 a w253444] at this
      exact this.symm


theorem w369441 {n ℓ : ℕ} (v : Fin n → Fin ℓ → ℚ) :
    ∃ I : Finset (Fin n), LinearIndepOn ℚ v (I : Set (Fin n)) ∧
      ∀ i, v i ∈ Submodule.span ℚ (v '' (I : Set (Fin n))) := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin n) => LinearIndepOn ℚ v (I : Set (Fin n)))
    Finset.card ⟨∅, by simp [linearIndepOn_empty]⟩
  rw [Finset.mem_filter] at hI
  refine ⟨I, hI.2, fun i => ?_⟩
  by_cases hi : i ∈ I
  · exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_coe.mpr hi))
  · by_contra w217862
    have w627888 : LinearIndepOn ℚ v ((insert i I : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hI.2, w217862⟩
    have := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w627888⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem w068250 {ℓ : ℕ} (w654880 : Matrix (Fin ℓ) (Fin ℓ) ℤ) (X : ℤ) (hX1 : 1 ≤ X)
    (hX : ∀ k l, |w654880 k l| ≤ X) (i j : Fin ℓ) : |w654880.adjugate i j| ≤ ℓ.factorial * X ^ ℓ := by
  rw [Matrix.adjugate_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := w654880.updateRow j (Pi.single i 1)) (x := X) ?_
  · simpa [nsmul_eq_mul] using h
  · intro k l
    simp only [AbsoluteValue.abs_apply]
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
        omega
      · simp [hl]
        omega
    · rw [Matrix.updateRow_ne hk]
      exact hX k l

theorem w136970 {ℓ : ℕ} (w892880 : Matrix (Fin ℓ) (Fin ℓ) ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i j, ‖w892880 i j‖ ≤ K) (y : Fin ℓ → ℂ) : ‖Matrix.mulVec w892880 y‖ ≤ ℓ * K * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, w892880 i j * y j‖ ≤ ∑ j, ‖w892880 i j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin ℓ, K * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hK i j) (norm_le_pi_norm y j) (norm_nonneg _) hK0
    _ = ℓ * K * ‖y‖ := by simp; ring

theorem w130237 {ℓ : ℕ} (w654880 : Matrix (Fin ℓ) (Fin ℓ) ℤ) (w557112 : w654880.det ≠ 0) (X : ℤ)
    (hX1 : 1 ≤ X) (hX : ∀ k l, |w654880 k l| ≤ X) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * ‖Matrix.mulVec (w654880.map (Int.cast : ℤ → ℂ)) E‖ := by
  have hadj : (w654880.map (Int.cast : ℤ → ℂ)).adjugate = w654880.adjugate.map (Int.cast : ℤ → ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate w654880).symm
  have w591501 : (w654880.map (Int.cast : ℤ → ℂ)).det = (w654880.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det w654880).symm
  have key : (w654880.map (Int.cast : ℤ → ℂ)).det • E =
      Matrix.mulVec (w654880.map (Int.cast : ℤ → ℂ)).adjugate (Matrix.mulVec (w654880.map (Int.cast : ℤ → ℂ)) E) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : ‖E‖ ≤ ‖(w654880.map (Int.cast : ℤ → ℂ)).det • E‖ := by
    rw [norm_smul, w591501]
    have : (1 : ℝ) ≤ ‖(w654880.det : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs w557112
    nlinarith [norm_nonneg E]
  rw [key] at h1
  refine h1.trans (w136970 _ _ (by positivity) (fun i j => ?_) _)
  rw [hadj, Matrix.map_apply, Complex.norm_intCast]
  have := w068250 w654880 X hX1 hX i j
  have h2 : ((|w654880.adjugate i j| : ℤ) : ℝ) ≤ ((ℓ.factorial * X ^ ℓ : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

theorem w519424 (ℓ d0 : ℕ) (w579870 : 1 ≤ d0) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ)
    (hA : LinearIndependent ℚ (fun k => A k)) (z : Fin ℓ → Fin ℓ → ℤ)
    (hz : ∀ k l, (d0 : ℚ) * A k l = z k l) (w488775 : ℝ) (w259668 : 1 ≤ w488775)
    (hb : ∀ k l, |((A k l : ℚ) : ℝ)| ≤ w488775) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ ℓ * ℓ.factorial * (2 * d0 * w488775) ^ ℓ * d0 *
      ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
  let w654880 : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of z
  have w428092 : w654880.map (Int.cast : ℤ → ℚ) = (d0 : ℚ) • A := by
    ext k l
    simp [w654880, ← hz k l]
  have w152692 : A.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero
  have w557112 : w654880.det ≠ 0 := by
    intro h0
    have h1 : ((w654880.det : ℤ) : ℚ) = (w654880.map (Int.cast : ℤ → ℚ)).det :=
      (Int.castRingHom ℚ).map_det w654880
    rw [w428092, Matrix.det_smul, h0, Int.cast_zero] at h1
    have hd : (d0 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d0 ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hd) w152692 h1.symm
  have w685997 : (1 : ℝ) ≤ d0 := by exact_mod_cast w579870
  set X : ℤ := max ⌈(d0 : ℝ) * w488775⌉ 1 with w836095
  have hX1 : 1 ≤ X := le_max_right _ _
  have hzr : ∀ k l, ((z k l : ℤ) : ℝ) = (d0 : ℝ) * ((A k l : ℚ) : ℝ) := by
    intro k l
    have := congrArg (fun q : ℚ => (q : ℝ)) (hz k l)
    push_cast at this
    exact this.symm
  have hX : ∀ k l, |w654880 k l| ≤ X := by
    intro k l
    have h1 : ((|z k l| : ℤ) : ℝ) ≤ (d0 : ℝ) * w488775 := by
      push_cast
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d0)]
      exact mul_le_mul_of_nonneg_left (hb k l) (by positivity)
    have h2 : |z k l| ≤ ⌈(d0 : ℝ) * w488775⌉ := by
      have := h1.trans (Int.le_ceil ((d0 : ℝ) * w488775))
      exact_mod_cast this
    exact h2.trans (le_max_left _ _)
  have w978978 : (X : ℝ) ≤ 2 * d0 * w488775 := by
    have h1 : ((X : ℤ) : ℝ) = max ((⌈(d0 : ℝ) * w488775⌉ : ℤ) : ℝ) 1 := by
      rw [w836095]; push_cast; rfl
    rw [h1]
    have h2 := Int.ceil_lt_add_one ((d0 : ℝ) * w488775)
    have h3 : (1 : ℝ) ≤ d0 * w488775 := by nlinarith
    apply max_le <;> nlinarith
  have w495259 : Matrix.mulVec (w654880.map (Int.cast : ℤ → ℂ)) E = (d0 : ℂ) • fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (fun q : ℚ => (q : ℂ)) (hz k l)
    push_cast at this
    simp only [w654880, Matrix.of_apply]
    rw [← this]
    ring
  have h := w130237 w654880 w557112 X hX1 hX E
  rw [w495259, norm_smul, Complex.norm_natCast] at h
  refine h.trans ?_
  have w966046 : (0 : ℝ) ≤ X := by exact_mod_cast (zero_le_one.trans hX1)
  have hp : (X : ℝ) ^ ℓ ≤ (2 * d0 * w488775) ^ ℓ := pow_le_pow_left₀ w966046 w978978 ℓ
  have hn := norm_nonneg (fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l)
  have : (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) ≤ ℓ * ℓ.factorial * (2 * d0 * w488775) ^ ℓ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) * ((d0 : ℝ) * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖)
      = ((ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by ring
    _ ≤ ℓ * ℓ.factorial * (2 * d0 * w488775) ^ ℓ * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
        gcongr

theorem w096526 : w211692.GL.w603200 := by
  intro n ℓ T hT ε d0 w579870 hint C hC
  classical
  choose w733844 hzf using hint
  have w000881 : ∀ᶠ m in w947202, ∃ I : Finset (Fin n), LinearIndepOn ℚ (ε m) (I : Set (Fin n)) ∧
      ∀ i, ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) :=
    Eventually.of_forall fun m => w369441 (ε m)
  obtain ⟨I, hI⟩ := (Ultrafilter.eventually_exists_iff (f := Filter.hyperfilter ℕ)).mp w000881
  let w774279 : Fin I.card → Fin n := fun k => (I.equivFin.symm k : Fin n)
  have hrange : Set.range w774279 = (I : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (I.equivFin.symm k).2
    · intro hx
      exact ⟨I.equivFin ⟨x, hx⟩, by simp [w774279]⟩
  have hli : ∀ m, LinearIndepOn ℚ (ε m) (I : Set (Fin n)) →
      LinearIndependent ℚ (fun k => ε m (w774279 k)) := by
    intro m h
    exact h.linearIndependent.comp (fun k => I.equivFin.symm k) I.equivFin.symm.injective
  have w477261 : ∀ m, Submodule.span ℚ (ε m '' (I : Set (Fin n))) =
      Submodule.span ℚ (Set.range fun k => ε m (w774279 k)) := by
    intro m
    rw [← hrange, ← Set.range_comp]
    rfl
  have hρ : ∀ m i, ∃ c : Fin I.card → ℚ,
      ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) → ε m i = ∑ k, c k • ε m (w774279 k) := by
    intro m i
    by_cases h : ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n)))
    · rw [w477261, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using hρ
  refine ⟨I.card, w774279, ρ, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hI.exists
    have := (hli m hm.1).fintype_card_le_finrank
    simpa using this
  · filter_upwards [hI] with m hm i
    exact hρ m i (hm.2 i)
  · intro hℓ
    subst hℓ
    set Q : ℝ := I.card * I.card.factorial * (2 * d0 * max C 1) ^ I.card * d0 with hQ
    refine ⟨((I.card + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hI, hC, hT.1.eventually_ge_atTop Q] with m hm w906346 w082438 E
    have w857782 : 1 ≤ T m := hT.2 m
    have w259668 : 1 ≤ max C 1 * T m := by
      have := le_max_right C 1
      nlinarith
    have hb : ∀ k l, |((Matrix.of (fun k l => ε m (w774279 k) l) k l : ℚ) : ℝ)| ≤ max C 1 * T m := by
      intro k l
      simp only [Matrix.of_apply]
      refine (w906346 (w774279 k) l).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)
    have hz : ∀ k l, (d0 : ℚ) * Matrix.of (fun k l => ε m (w774279 k) l) k l = w733844 m (w774279 k) l := by
      intro k l
      simp only [Matrix.of_apply]
      exact hzf m (w774279 k) l
    have h := w519424 I.card d0 w579870 (Matrix.of fun k l => ε m (w774279 k) l) (hli m hm.1)
      (fun k l => w733844 m (w774279 k) l) hz (max C 1 * T m) w259668 hb E
    simp only [Matrix.of_apply] at h
    refine h.trans ?_
    have hn := norm_nonneg (fun k => ∑ l, ((ε m (w774279 k) l : ℚ) : ℂ) * E l)
    rw [Real.rpow_natCast]
    have e1 : (I.card : ℝ) * I.card.factorial * (2 * d0 * (max C 1 * T m)) ^ I.card * d0 =
        Q * T m ^ I.card := by
      rw [hQ, mul_pow]
      ring
    rw [e1]
    have : Q * T m ^ I.card ≤ T m ^ (I.card + 1) := by
      rw [pow_succ]
      have : 0 ≤ T m ^ I.card := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hn


theorem w880514 {w247127 w187560 c : ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : ⌊(w247127 - c).re / s⌋ = ⌊(w187560 - c).re / s⌋) (h2 : ⌊(w247127 - c).im / s⌋ = ⌊(w187560 - c).im / s⌋) :
    ‖w247127 - w187560‖ ≤ 2 * s := by
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have a2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at a1 a2
  have e1 : (w247127 - c).re - (w187560 - c).re = (w247127 - w187560).re := by simp
  have e2 : (w247127 - c).im - (w187560 - c).im = (w247127 - w187560).im := by simp
  rw [e1] at a1
  rw [e2] at a2
  calc ‖w247127 - w187560‖ ≤ |(w247127 - w187560).re| + |(w247127 - w187560).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by linarith

theorem w657354 {y R : ℝ} (h : |y| ≤ R) :
    ⌊y⌋ ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 := abs_le.mp h
  have f1 := Int.sub_one_lt_floor y
  have f2 := Int.floor_le y
  have c1 := Int.le_ceil R
  constructor
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith

theorem v410400 (k : ℕ) (M : ℤ) (hM : 0 ≤ M) :
    (((Fintype.piFinset fun _ : Fin k => Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).card : ℕ) : ℝ) =
      ((2 * (M : ℝ) + 1) ^ 2) ^ k := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product]
  have h := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
  have h2 : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
    have h' : (((Finset.Icc (-M) M).card : ℤ) : ℝ) = ((M + 1 - -M : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  push_cast
  rw [h2]
  ring

theorem w086550 : w211692.GL.w755398 := by
  intro w783446 hpc α T hT S k φ hφ hS
  classical
  obtain ⟨η, hη, w750531⟩ := hS
  have w578897 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η' : ℝ := η / (16 * ((k : ℝ) + 1)) with w539508
  have w018422 : 0 < η' := by positivity
  have w527486 : η / 2 = η' * ((8 * (k + 1) : ℕ) : ℝ) := by
    rw [w539508]
    push_cast
    field_simp
    ring
  have w857782 : ∀ m, 1 ≤ T m := hT.2
  have w404670 : ∀ m, 0 ≤ T m := fun m => zero_le_one.trans (w857782 m)
  have hu1 : ∀ m, 1 ≤ T m ^ η' := fun m => Real.one_le_rpow (w857782 m) w018422.le
  have w462571 : ∀ m (j : ℕ), T m ^ (η' * (j : ℝ)) = (T m ^ η') ^ j := fun m j => by
    rw [Real.rpow_mul (w404670 m), Real.rpow_natCast]
  choose C hC using fun i => hφ i η' w018422
  set Cb : ℝ := 1 + ∑ i, |C i| with w155199
  have w123623 : 1 ≤ Cb := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i))
    linarith
  have w690237 : ∀ i, C i ≤ Cb := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C j))
      (Finset.mem_univ i)
    have := le_abs_self (C i)
    linarith
  let w349996 : Fin k → ℕ → ℂ := fun i m =>
    if h : ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C i * T m ^ η' then h.choose else 0
  have w951016 : ∀ᶠ m in w947202, ∀ i, ∀ x ∈ S m, ‖φ i m x - w349996 i m‖ ≤ Cb * T m ^ η' := by
    filter_upwards [Filter.eventually_all.mpr hC] with m hm i x hx
    have h := hm i
    simp only [w349996, dif_pos h]
    exact (h.choose_spec x hx).trans
      (mul_le_mul_of_nonneg_right (w690237 i) (Real.rpow_nonneg (w404670 m) _))
  let s : ℕ → ℝ := fun m => (T m ^ η')⁻¹ / 2
  have hs : ∀ m, 0 < s m := fun m => by
    have := hu1 m
    have : 0 < T m ^ η' := by linarith
    simp only [s]
    positivity
  let w892880 : ℕ → ℤ := fun m => ⌈Cb * T m ^ η' / s m⌉ + 1
  let cell : ℕ → α → Fin k → ℤ × ℤ := fun m x i =>
    (⌊(φ i m x - w349996 i m).re / s m⌋, ⌊(φ i m x - w349996 i m).im / s m⌋)
  let box : ℕ → Finset (Fin k → ℤ × ℤ) := fun m =>
    Fintype.piFinset fun _ => Finset.Icc (-w892880 m) (w892880 m) ×ˢ Finset.Icc (-w892880 m) (w892880 m)
  let w511153 : ℕ → Finset (Finset α) := fun m =>
    (box m).image fun v => (S m).filter fun x => cell m x = v
  have hK : ∀ᶠ m in w947202, ((4 * Cb + 5) ^ 2) ^ k ≤ T m ^ η' :=
    ((tendsto_rpow_atTop w018422).comp hT.1).eventually_ge_atTop _
  have hcov : ∀ᶠ m in w947202, ((w511153 m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ w511153 m, x ∈ B := by
    filter_upwards [w951016, hK] with m hm w691230
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : ((w511153 m).card : ℝ) ≤ ((box m).card : ℝ) := by exact_mod_cast Finset.card_image_le
      have w221876 : 0 ≤ Cb * T m ^ η' / s m := by
        have := hu1 m
        have := hs m
        positivity
      have w646646 : 0 ≤ w892880 m := by
        have := Int.ceil_nonneg w221876
        simp only [w892880]
        omega
      have h2 : ((box m).card : ℝ) = ((2 * (w892880 m : ℝ) + 1) ^ 2) ^ k := v410400 k (w892880 m) w646646
      have hu := hu1 m
      have hR : Cb * T m ^ η' / s m = 2 * Cb * (T m ^ η') ^ 2 :=   by
        simp only [s]
        have : T m ^ η' ≠ 0 := by positivity
        field_simp
      have hM : 2 * (w892880 m : ℝ) + 1 ≤ (4 * Cb + 5) * (T m ^ η') ^ 2 := by
        have hc := Int.ceil_lt_add_one (Cb * T m ^ η' / s m)
        have hu2 : 1 ≤ (T m ^ η') ^ 2 := one_le_pow₀ hu
        simp only [w892880]
        push_cast
        rw [hR] at hc ⊢
        nlinarith
      have hMp : 0 ≤ 2 * (w892880 m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ w892880 m := by exact_mod_cast w646646
        linarith
      have h3 : ((2 * (w892880 m : ℝ) + 1) ^ 2) ^ k ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
        gcongr
      rw [w527486, w462571]
      calc ((w511153 m).card : ℝ) ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
            rw [← h2] at h3
            exact h1.trans h3
        _ = ((4 * Cb + 5) ^ 2) ^ k * (T m ^ η') ^ (4 * k) := by
            rw [show ((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2 = (4 *    Cb + 5) ^ 2 * (T m ^ η') ^ 4 by ring,
              mul_pow, ← pow_mul, ← pow_mul (T m ^ η') 4 k]
        _ ≤ T m ^ η' * (T m ^ η') ^ (4 * k) := by
            gcongr
        _ = (T m ^ η') ^ (4 * k + 1) := by ring
        _ ≤ (T m ^ η') ^ (8 * (k + 1)) := pow_le_pow_right₀ hu     (by omega)
    · refine ⟨(S m).filter fun y => cell m y = cell m x,
        Finset.mem_image.mpr ⟨cell m x, ?_, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_product]
      have hb := hm i x hx
      have w795422 : |(φ i m x - w349996 i m).re / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (hs m).le
      have w588651 : |(φ i m x - w349996 i m).im / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) (hs m).le
      exact ⟨w657354 w795422, w657354 w588651⟩
  obtain ⟨S', hsub, w619423, hB⟩ := hpc α T hT.1 S η hη w750531 w511153 hcov
  have w713276 : Nonempty α := by
    obtain ⟨m, hm⟩ := w750531.exists
    have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [w857782 m]) η
    have hc : 0 < (S m).card := by exact_mod_cast this.trans_le hm
    obtain ⟨x, _⟩ := Finset.card_pos.mp hc
    exact ⟨x⟩
  let x0 : ℕ → α := fun m => if h : (S' m).Nonempty then h.choose else Classical.arbitrary α
  have hx0 : ∀ᶠ m in w947202, x0 m ∈ S' m := by
    obtain ⟨w449444, _, hS'⟩ := w619423
    filter_upwards [hS'] with m hm
    have : 0 < T m ^ w449444 := Real.rpow_pos_of_pos (by linarith [w857782 m]) w449444
    have hc : 0 < (S' m).card := by exact_mod_cast this.trans_le hm
    have hn := Finset.card_pos.mp hc
    simp only [x0, dif_pos hn]
    exact hn.choose_spec
  refine ⟨S', x0, η', hsub, w619423, w018422, hx0, fun i => ?_⟩
  filter_upwards [hB, hx0] with m w536209 w195673 x hx
  obtain ⟨B, w236528, w541748⟩ := w536209
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp w236528
  have c1 := (Finset.mem_filter.mp (w541748 hx)).2
  have c2 := (Finset.mem_filter.mp (w541748 w195673)).2
  have hc : cell m x i = cell m (x0 m) i := by rw [c1, c2]
  simp only [cell, Prod.mk.injEq] at hc
  have := w880514 (hs m) hc.1 hc.2
  calc ‖φ i m x - φ i m (x0 m)‖ ≤ 2 * s m := this
    _ = T m ^ (-η') := by
        simp only [s]
        rw [Real.rpow_neg (w404670 m)]
        ring

end

end w211692.GL.w346867
