import P.M54040

noncomputable section
namespace w439130.w078010
open NumberField Matrix

namespace w105661

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem w575164 {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem w792795 {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end w105661

open w105661 in
theorem w695421 : w105661 := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := w213331 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := w124352 M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact w575164 (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact w792795 (ha w l)
  · rintro a b ⟨w404379, hao⟩ ⟨w108647, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact w575164 (w404379 w hw l) (w108647 w hw l)
    · rw [Pi.add_apply]
      exact w575164 (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨w404379, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact w792795 (w404379 w hw l)
    · rw [Pi.neg_apply]
      exact w792795 (hao w hw k)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open scoped Classical

namespace w132026

variable {F ι : Type} [Field F] {s : ℕ}

def w684516 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem w958248 (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    w684516 j a (Fin.castLE j.is_le k) = a k := by
  simp [w684516]

theorem w105616 (j : Fin (s + 1)) :
    Function.Injective (w684516 (F := F) j) := by
  intro a b h
  funext k
  rw [← w958248 j a k, ← w958248 j b k, h]

theorem w235878 (j : Fin (s + 1)) (k : Fin j) :
    w684516 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [w684516, h, Pi.single_apply, Fin.ext_iff]
  · have w713276 : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [w684516, h, w713276]

theorem w161364 (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ w684516 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [w684516, h]
  · intro k
    rw [w958248]

theorem w544109 [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    w849024 V C j *ᵥ a = V *ᵥ (C *ᵥ w684516 j a) := by
  rw [w849024, w161364, mulVec_mulVec]

theorem w385811 [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * w849024 V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ w684516 j a) := by
  rw [← mulVec_mulVec, w544109, mulVec_mulVec]

section w262670
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem w681933 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ w213331 (w849024 V C j) Φ ↔
      C *ᵥ w684516 j a ∈ w213331 V Φ := by
  simp only [w213331, Set.mem_ofPred_eq, w385811]

theorem w574246 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    w109674 (w849024 V C j) a = w109674 V (C *ᵥ w684516 j a) := by
  simp only [w109674, w544109]

end w262670

def w487537 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ w684516 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [w684516, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [w684516, Pi.smul_apply]
    split_ifs <;> simp

theorem w052887 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(w487537 C j) = fun a => C *ᵥ w684516 j a :=
  rfl

theorem w649030 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ w684516 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [w235878, mulVec_single_one]
  rfl

theorem w173501 (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ w684516 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ w684516 j _ = _
  rw [w649030]
  rfl

end w132026

open w132026 in
theorem w770077 : w132026 := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ w684516 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (w105616 j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha w477261 => ?_⟩, fun k => ?_⟩
  · rw [w544109, w544109] at h
    exact hinj (hV.1 h)
  · rw [w681933, w649030]
    exact (hC.2 _).1
  · rw [w681933] at ha
    rw [w574246, w574246, w649030]
    refine (hC.2 _).2 _ ha fun hmem => w477261 ?_
    have h' := Submodule.span_mono (R := F) (w173501 C j k) hmem
    rw [← w052887 (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [w574246, w649030]

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open Matrix

namespace w952857

variable {L ι : Type} {n : ℕ}

theorem w740436 (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem w838292 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, w740436]

theorem w216980 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, w838292] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end w952857

theorem w727181 : w952857 := by
  intro L ι _ _ _ w n M ⟨τ₀, w242663⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have w557112 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact w242663 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, w557112, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, w952857.w216980 M τ w557112 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos w557112)).mpr (hτ _)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open w439130.v447140.v804606 (w729542 w134705)
open scoped Classical

namespace w263885

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev w105394 : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def w465175 (x : w105394 F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def w803038 : (index F × Fin n → ℝ) ≃ₗ[ℝ] w105394 F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k =>
      ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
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

end
