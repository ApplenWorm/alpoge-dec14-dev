import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ}

private def w374670 (γ : v460876 g ℤ) (τ : w300491 g) : w300491 g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma w809892 (τ : w300491 g) (hτ : τ.IsSymm) : sym (w074208 τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, w074208, h]
  · simp only [sym, w074208, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma w016746 (v : w541248 g) : w074208 (sym v) = v := by
  funext p
  simp [sym, w074208, p.2]

private lemma w622025 (v : w541248 g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma w308974 (γ : w467740 g) (τ : w300491 g) :
    w154094 ℂ γ * fromRows τ (1 : w300491 g) = fromRows (w374670 γ.1 τ) (den γ.1 τ) := by
  unfold w154094
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, w374670]

private lemma w964018 (γ : w467740 g) :
    (w154094 ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * w154094 ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [w154094] using h

private lemma w294677 (X N : w300491 g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma w154238 (γ : w467740 g) (τ : w300491 g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * w374670 γ.1 τ = (w374670 γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := w294677 (w374670 γ.1 τ) (den γ.1 τ)
  rw [← w308974, transpose_mul] at e1
  set P := fromRows τ (1 : w300491 g)
  set G := w154094 ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, w964018, w294677, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma w651393 (γ : w467740 g) (τ : w300491 g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (v089970 γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := w154238 γ τ hτ
  change (w374670 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = w374670 γ.1 τ * (den γ.1 τ)⁻¹
  calc (w374670 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((w374670 γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * w374670 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = w374670 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma w948336 (γ : w467740 g) (τ : w300491 g) (hN : (den γ.1 τ).det ≠ 0) :
    w154094 ℂ γ * fromRows τ (1 : w300491 g) = fromRows (v089970 γ.1 τ) (1 : w300491 g) * den γ.1 τ := by
  rw [w308974, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (w374670 γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma w192163 (γ' γ : w467740 g) : w154094 ℂ (γ' * γ) = w154094 ℂ γ' * w154094 ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma w499414 (γ' γ : w467740 g) (τ : w300491 g) (hN : (den γ.1 τ).det ≠ 0) :
    w154094 ℂ (γ' * γ) * fromRows τ (1 : w300491 g) =
      fromRows (w374670 γ'.1 (v089970 γ.1 τ) * den γ.1 τ) (den γ'.1 (v089970 γ.1 τ) * den γ.1 τ) := by
  rw [w192163, Matrix.mul_assoc, w948336 γ τ hN, ← Matrix.mul_assoc,
    w308974, fromRows_mul]

private lemma w240045 (s : Set (w541248 g)) : w906474 ℂ (fun w : w541248 g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w612121 g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w612121 g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma w659840 (hU : w383021) (M K : w300491 g) (s : Set (w541248 g)) :
    w906474 ℂ (fun w : w541248 g => M * sym w + K) s := by
  have hM : w906474 ℂ (fun _ : w541248 g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (w541248 g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (w240045 s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma w627345 (hU : w383021) (γ : w467740 g) (v : w541248 g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (w177209 γ) v := by
  have hX := w659840 hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := w659840 hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (w541248 g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (w541248 g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem w365646 : w648663 := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : v089970 (1 : w467740 g).1 (sym v) = sym v := by
      have e : ((1 : w467740 g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [v089970, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [w177209, h1, w016746]
  have hsym : sym (w177209 γ v) = v089970 γ.1 (sym v) :=
    w809892 _ (w651393 γ _ (w622025 v) hN)
  refine ⟨w627345 hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact w948336 γ (sym v) hN
  · have e := w499414 γ' γ (sym v) hN
    rw [w308974] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show w074208 _ = w074208 (v089970 γ'.1 (sym (w177209 γ v)))
    rw [hsym]
    congr 1
    change w374670 (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      w374670 γ'.1 (v089970 γ.1 (sym v)) * (den γ'.1 (v089970 γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end w810138.w468798
