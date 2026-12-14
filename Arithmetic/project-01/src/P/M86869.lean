import P.M13966

noncomputable section
namespace w439130.w078010
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open w439130.v447140.v804606 (w729542 w134705)
open scoped Classical

namespace w263885

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev w105394 : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) × ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def w465175 (x : w105394 F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def w803038 : (index F × Fin n → ℝ) ≃ₗ[ℝ] w105394 F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k => ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := w465175 F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [w465175]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [w465175]

variable {F n}

def w291295 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    w105394 F n →ₗ[ℝ] w105394 F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem w667107 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (w291295 G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [w291295, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def w513803 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((w803038 F n).symm.toLinearMap ∘ₗ w291295 G ∘ₗ
    (w803038 F n).toLinearMap)

theorem w094388 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(w513803 G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (w291295 G) (w803038 F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [w513803, LinearMap.det_toMatrix', h, w667107, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem w068933 (z : Fin n → F) :
    w803038 F n (w729542 F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [w803038, w134705, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [w803038, w134705, mixedEmbedding_apply_isComplex]

theorem w511865 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    w513803 G *ᵥ w729542 F n z = w465175 F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [w513803, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, w068933]
  change w465175 F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [w291295, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [w291295, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end w263885

open w263885 in
theorem w777066 : w263885 := by
  intro F _ _ n G
  refine ⟨w513803 G, (w094388 G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [w511865] at h
    simp only [w465175] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [w511865] at h0 h1
    simp only [w465175, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end w439130.w078010
