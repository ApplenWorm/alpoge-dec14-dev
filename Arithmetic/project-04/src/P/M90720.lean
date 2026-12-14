module
public import P.M10717

@[expose] public section

noncomputable section

namespace w387988.w875162

open w387988 Module Matrix
open scoped Classical

namespace w652378

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ w316265 W}

private theorem w659062 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    w465311 W (σ * τ) P = w465311 W σ (w465311 W τ P) := by
  cases P <;> rfl

private theorem w150913 (P : w316265 W) : w465311 W 1 P = P := by
  cases P <;> rfl

private theorem w518739 (he : w900482 W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    w465311 W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have w573381 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, w573381, map_zero, map_zero]

private def w049093 (he : w900482 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Classical.choose (AddMonoidHom.mem_range.mp (w518739 he σ v))

private theorem w372870 (he : w900482 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (w049093 he σ v) = w465311 W σ (e v) :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp (w518739 he σ v))

private def w717318 (he : w900482 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := w049093 he σ
  map_zero' := he.1 (by rw [w372870, map_zero, map_zero])
  map_add' v w := he.1 (by rw [map_add, w372870, w372870, w372870, map_add, map_add])

private def w823589 (he : w900482 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((w717318 he σ).toZModLinearMap p)

private theorem w854243 (he : w900482 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (w823589 he σ *ᵥ v) = w465311 W σ (e v) := by
  rw [w823589, LinearMap.toMatrix'_mulVec]
  exact w372870 he σ v

private theorem w628891 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private def w670161 (he : w900482 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := w823589 he
  map_one' := w628891 fun v => he.1 (by rw [w854243, w150913, one_mulVec])
  map_mul' σ τ := w628891 fun v => he.1 (by
    rw [w854243, ← mulVec_mulVec, w854243, w854243, w659062])

private def w951080 (he : w900482 W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (w670161 he).toHomUnits

private theorem w056013 (he : w900482 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : w465311 W σ (e v) = e ((w951080 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  (w854243 he σ v).symm


private def w445631 : w316265 W → Set (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

private theorem w907671 (P : w316265 W) : (w445631 P).Finite := by
  cases P <;> simp [w445631]

private theorem w873607 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W)
    (h : ∀ z ∈ w445631 P, σ z = z) : w465311 W σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    simp only [w445631, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
    simp [w465311, WeierstrassCurve.Affine.Point.map_some, h.1, h.2]

private def w842804 (e : (Fin 2 → ZMod p) →+ w316265 W) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (⋃ v, w445631 (e v))

private theorem w995547 : FiniteDimensional F (w842804 e) := by
  have : Finite (⋃ v, w445631 (e v)) := (Set.finite_iUnion fun v => w907671 _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem w210110 (he : w900482 W p e) :
    (w842804 e).fixingSubgroup ≤ (w951080 he).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext1
  refine w628891 fun v => he.1 ?_
  rw [← w056013 he, Units.val_one, one_mulVec]
  refine w873607 σ _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z ?_
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨v, hz⟩)

private theorem w645368 (he : w900482 W p e) (H : Subgroup (GL (Fin 2) (ZMod p))) :
    IsOpen (H.comap (w951080 he) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have := w995547 (e := e)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (w842804 e))
  refine (w210110 he).trans fun σ hσ => ?_
  rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hσ]
  exact H.one_mem

private theorem w708887 [NumberField F]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) (h0 : S.index ≠ 0) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ S.index ∧
      K.fixingSubgroup ≤ S := by
  set K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, Subgroup.isClosed_of_isOpen S hS⟩
  have hfd : FiniteDimensional F K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [hK]; exact hS)
  refine ⟨K, hfd, ?_, hK.le⟩
  have : S.FiniteIndex := ⟨h0⟩
  rw [← AlgHom.card F K (AlgebraicClosure F), Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_surjective (Quotient.lift (s := QuotientGroup.leftRel S)
    (fun σ => (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val) ?_) ?_
  · intro σ τ hστ
    have hmem : σ⁻¹ * τ ∈ K.fixingSubgroup := hK ▸ QuotientGroup.leftRel_apply.mp hστ
    ext x
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2
    calc σ x = σ ((σ⁻¹ * τ) x) := by rw [hx]
      _ = τ x := by simp [AlgEquiv.mul_apply]
  · intro φ
    refine ⟨QuotientGroup.mk (AlgEquiv.ofBijective (φ.liftNormal (AlgebraicClosure F))
      (AlgHom.normal_bijective F _ _ _)), ?_⟩
    ext x
    exact φ.liftNormal_commutes (AlgebraicClosure F) x

private theorem w668913 [NumberField F] (he : w900482 W p e)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hA : w664135 A) (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hH : ∀ σ, w951080 he σ ∈ H → (w951080 he σ : Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ ∈ A)
    (h0 : H.relIndex (w951080 he).range ≠ 0) (w264636 : H.relIndex (w951080 he).range ≤ 60) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
      FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ w664135 A ∧
      ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, w465311 W σ (e a) = e (a ᵥ* g) := by
  rw [← Subgroup.index_comap] at h0 w264636
  obtain ⟨K, hfd, w795580, hK⟩ := w708887 _ (w645368 he H) h0
  refine ⟨K, A, hfd, w795580.trans w264636, hA, fun σ hσ => ⟨_, hH σ (hK hσ), ?_, fun a => ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [vecMul_transpose]
    exact w056013 he σ a

private theorem w864850 {J M : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J)
    (h : M * J = J * M) : ∃ s t : ZMod p, M = s • 1 + t • J := by
  obtain ⟨w592256, hsq⟩ := w513829
  rw [trace_fin_two] at w592256
  have hb : J 0 1 ≠ 0 := by
    intro hb
    apply hsq (J 0 0)
    rw [det_fin_two, hb]
    linear_combination J 0 0 * w592256
  have w783849 := congrFun (congrFun h 0) 0
  have w254759 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at w783849 w254759
  set t := M 0 1 / J 0 1
  have ht : t * J 0 1 = M 0 1 := div_mul_cancel₀ _ hb
  refine ⟨M 0 0 - t * J 0 0, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [ht]
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * w783849 - J 1 0 * ht
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * w254759 + (J 0 0 - J 1 1) * ht

private theorem w591707 {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ≠ 0)
    {v w : Fin 2 → ZMod p} (w961853 : v ≠ 0) (w573381 : N *ᵥ v = 0) (hw : N *ᵥ w = 0) : ∃ c : ZMod p, w = c • v := by
  obtain ⟨i, hi⟩ : ∃ i, N i 0 ≠ 0 ∨ N i 1 ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  have w830936 := congrFun w573381 i
  have w641249 := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at w830936 w641249
  have hD : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with hi | hi
    · apply mul_left_cancel₀ hi
      linear_combination w 1 * w830936 - v 1 * w641249
    · apply mul_left_cancel₀ hi
      linear_combination v 0 * w641249 - w 0 * w830936
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => w961853 (by ext k; fin_cases k <;> simp [h0, h1])
    have hw0 : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
    refine ⟨w 1 / v 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, (mul_eq_zero.1 hw0).resolve_left h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hD

private theorem w340125 (hp2 : (2 : ZMod p) ≠ 0) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w592256 : J.trace = 0) (w557112 : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M * J = J * M →
      ∃ c : ZMod p, M *ᵥ v = c • v := by
  rw [trace_fin_two] at w592256
  set N := J - a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hN : N ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [N] at h0 h1
    have h2 : 2 * a = 0 := by linear_combination w592256 - h0 - h1
    have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_left hp2
    exact w557112 (by linear_combination ha - a * ha0)
  have w490760 : N.det = 0 := by
    rw [det_fin_two] at ha ⊢
    simp [N]
    linear_combination ha - a * w592256
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 w490760
  refine ⟨v, w961853, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := w591707 hN w961853 w573381 (w := M *ᵥ v) (by
    have hNM : N * M = M * N := by
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM]
    rw [mulVec_mulVec, hNM, ← mulVec_mulVec, w573381, mulVec_zero])
  exact ⟨c, hc⟩

private theorem w250080 (hp2 : (2 : ZMod p) ≠ 0) {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w513829 : J.det ≠ 0) (hg : g.det ≠ 0) (h1 : g * J = J * g) (h2 : g * J = -(J * g)) : False := by
  have h : (2 : ZMod p) • (J * g) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h1 ▸ h2)
  have hz := congrArg det ((smul_eq_zero.mp h).resolve_left hp2)
  rw [det_mul, Matrix.det_zero] at hz
  exact mul_ne_zero w513829 hg hz

end w652378

open w652378 in
theorem w888405 : w652378 := by
  intro w851231 w357396 F _ _ W p _ e w729210 he w619423
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have w745082 : ∀ σ, (w951080 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  by_cases w139292 : p ∣ Nat.card (w951080 he).range
  · rcases w851231 p _ w139292 with ⟨v, w961853, w573381⟩ | w862524
    · refine w668913 he (w859511 v) (Or.inl ⟨v, w961853, rfl⟩) ⊤ (fun σ _ => ?_) (by simp) (by simp)
      obtain ⟨c, hc⟩ := w573381 _ ⟨σ, rfl⟩
      exact ⟨c, by rw [vecMul_transpose, hc]⟩
    · exfalso
      refine w619423 ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := w862524 g
      exact ⟨σ, fun v => by rw [w056013 he, hσ]; rfl⟩
  · rcases w357396 p _ w729210 w139292 with ⟨J, w592256, w557112, w513829⟩ | ⟨hidx, -⟩
    · set w898623 := Matrix.GeneralLinearGroup.mkOfDetNeZero J w557112
      set H := Subgroup.centralizer {w898623}
      have hcomm : ∀ σ, (w951080 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * w951080 he σ ∨
          (w951080 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * w951080 he σ) :=
        fun σ => w513829 _ ⟨σ, rfl⟩
      have w149917 : (w898623 : Matrix (Fin 2) (Fin 2) (ZMod p)) = J := rfl
      have hmem : ∀ σ, w951080 he σ ∈ H ↔
          (w951080 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * w951080 he σ := by
        intro σ
        rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul, w149917]
      have hidx : (H.comap (w951080 he)).index ≤ 2 ∧ (H.comap (w951080 he)).index ≠ 0 := by
        by_cases w264725 : ∀ σ, σ ∈ H.comap (w951080 he)
        · rw [(Subgroup.eq_top_iff' _).2 w264725, Subgroup.index_top]
          omega
        · push Not at w264725
          obtain ⟨σ₀, w645331⟩ := w264725
          rw [Subgroup.mem_comap, hmem] at w645331
          have hY := (hcomm σ₀).resolve_left w645331
          have h2 : (H.comap (w951080 he)).index = 2 := by
            refine Subgroup.index_eq_two_iff.2 ⟨σ₀, fun b => ?_⟩
            simp only [Subgroup.mem_comap, hmem]
            rw [map_mul, Units.val_mul]
            set X := (w951080 he b : Matrix (Fin 2) (Fin 2) (ZMod p))
            set Y := (w951080 he σ₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
            have hXY : (X * Y).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (w745082 b) (w745082 σ₀)
            rcases hcomm b with hX | hX
            · have hP : X * Y * J = -(J * (X * Y)) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, mul_assoc]
              exact Or.inr ⟨hX, fun h => w250080 hp2 w557112 hXY h hP⟩
            · have hP : X * Y * J = J * (X * Y) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
              exact Or.inl ⟨hP, fun h => w250080 hp2 w557112 (w745082 b) h hX⟩
          omega
      rw [Subgroup.index_comap] at hidx
      by_cases hs : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hs
        obtain ⟨v, w961853, w573381⟩ := w340125 hp2 w592256 w557112 ha
        refine w668913 he (w859511 v) (Or.inl ⟨v, w961853, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨c, hc⟩ := w573381 _ ((hmem σ).1 hσ)
        exact ⟨c, by rw [vecMul_transpose, hc]⟩
      · push Not at hs
        have w108903 : w903213 J := ⟨w592256, hs⟩
        have hJt : w903213 Jᵀ := ⟨by rwa [trace_transpose], by simpa [det_transpose] using hs⟩
        refine w668913 he (w304081 Jᵀ) (Or.inr ⟨Jᵀ, hJt, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨s, t, hst⟩ := w864850 w108903 ((hmem σ).1 hσ)
        exact ⟨s, t, by rw [hst, transpose_add, transpose_smul, transpose_one, transpose_smul]⟩
    · have w961853 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      refine w668913 he (w859511 ![1, 0]) (Or.inl ⟨_,               w961853, rfl⟩) (Subgroup.center _)
        (fun σ hσ => ?_) (by omega) (by omega)
      obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hσ
      refine ⟨c, ?_⟩
      rw [vecMul_transpose, ← hc]
      ext i
      fin_cases i <;> simp

end w387988.w875162
