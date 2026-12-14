import P.M36082
import P.M69612
import P.M56481

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580

namespace w439130.w733592.w893592

open w013223 w195559

theorem w283196 (k F : Type) [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] : (⊤ : IntermediateField k F).FG :=
  IntermediateField.fg_of_fg_toSubalgebra _ (by
    rw [IntermediateField.top_toSubalgebra]
    exact Algebra.FiniteType.out)

theorem w045483 (hFI : w665913) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] (hk : (⊤ : IntermediateField ℚ k).FG) (Y : v827334 k K) {p m : ℕ} (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hf : (w454124 Y).w778047 m τ f) (F : Type) [Field F]
    [Algebra k F] [FiniteDimensional k F] :
    ∃ (H : MvPolynomial (Fin (Y.M + 1)) k) (d : ℕ), H.IsHomogeneous d ∧ aeval Y.x H ≠ 0 ∧
      ∀ y : Fin (Y.M + 1) → F, w405265 Y y → aeval y H = 0 := by
  obtain ⟨hp, ⟨w038838, g, hg, w695476⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have w029106 : f 0 ≠ 0 := by
    rintro h
    apply w038838
    simp [v440608, h]
  have hT : (PiTensorProduct.tprod K fun _ => w172914 k p τ : w187923 k K p m) ≠ 0 := by
    rintro h
    apply w038838
    simp [v440608, h]
  have w316654 : f j = g i₀ * f 0 := by
    have h := w695476 i₀
    simp only [v440608, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := w340495 Y f
  obtain ⟨G, w113447, hG, w860779, hfin⟩ := hFI k K Y (w454124 Y) p m e τ f q c hk hf hc hq
  have hS := hfin F ∅ (w283196 k F)
  let T := (hS.image fun v => v i₀).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, w761252 (minpoly k a) (q j) (q 0),
    w113447 + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => w752298 _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc w029106
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero w860779 h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [w768414 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have w502249 : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, w316654]
      field_simp
    rw [w502249] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy
    by_contra w713276
    simp only [map_mul, map_prod] at w713276
    have w312585 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul w713276)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul w713276)
    have w728137 := right_ne_zero_of_mul w713276
    let v : Fin p → F := fun i => aeval y (q i.succ) / aeval y (q 0)
    have w573381 : ∃ y, w405265 Y y ∧ aeval y G ≠ 0 ∧ (w454124 Y).w119656 ∅ y ∧
        ∀ i, v i * aeval y (q 0) = aeval y (q i.succ) :=
      ⟨y, hy, w312585, fun _ _ l => l.elim0, fun i => div_mul_cancel₀ _ h0⟩
    have ha : v i₀ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨v, w573381, rfl⟩
    apply Finset.prod_ne_zero_iff.mp w728137 (v i₀) ha
    rw [w768414 y _ _ _ h0, minpoly.aeval, mul_zero]

end w439130.w733592.w893592

namespace w439130.w733592

open w013223 w893592 in
theorem w558914 : w370111 := by
  intro hFI k _ _ V F _ _ _ hk w692779 hspec
  apply w692779
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := w144128 V
  have hc : V.v724479 (ι 0) ≠ 0 := (w261923 V _).not.2 (hι 0)
  have w423081 : (w454124 Y).w778047 m τ f :=
    ⟨hp, hind, fun i O hO => w321350 Y O (hreg i O hO)⟩
  obtain ⟨H, d, hH, w708344, w471291⟩ := w045483 hFI hk Y τ f w423081 F
  refine ⟨rename ι H, d, hH.rename_isHomogeneous,
    fun hmem => w708344 ((w964460 V Y ι hx hc hH).2 hmem), fun y hy => ?_⟩
  have w167635 : w405265 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun P e hP hPx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have w598021 : X i ∉ V.ideal := fun w598021 => hi (by simpa using hy.2 _ w598021)
      obtain ⟨j, rfl⟩ := hsurj i w598021
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((w964460 V Y ι hx hc hP).1 hPx)
  rw [aeval_rename]
  exact w471291 (y ∘ ι) w167635

end w439130.w733592
