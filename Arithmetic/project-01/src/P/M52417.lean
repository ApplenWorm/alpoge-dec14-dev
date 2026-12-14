import Mathlib
import P.M59757
set_option autoImplicit false

noncomputable section
namespace w810138.w468798
open Matrix Complex

variable {g : ℕ}

private lemma w452697 {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have w532320 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ w532320, Rat.num_div_den]

private lemma w553081 (w670872 : w347176) (w493922 : w806478) (γ : w467740 g) (hγ : w217070 4 γ.1 1) (τ : w300491 g)
    (hτ : τ ∈ w499241 g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : w768082 g → ℚ,
      w864701 τ (fun i => (y i : ℂ)) = κ * w864701 (v089970 γ.1 τ) (w154094 ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, w107972⟩ := ((w670872 g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := w452697 y
  have h := w107972 N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (w493922 g).1, (w493922 g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, w154094, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma w584458 (w493922 : w806478) {v : w541248 g} (w573381 : v ∈ w624951 g) (y : w768082 g → ℂ) :
    AnalyticAt ℂ (w864701 (sym v)) y :=
  ((w493922 g).2 v w573381 y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma w985990 (γ : w467740 g) :
    w154094 ℂ γ * Matrix.J (Fin g) ℂ * (w154094 ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have w513829 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [w513829] at h
  exact h

private lemma w751527 (w493922 : w806478) (γ : w467740 g) {v v' : w541248 g} (w573381 : v ∈ w624951 g) (hv' : v' ∈ w624951 g)
    (j : w300491 g) (hP : w154094 ℂ γ * fromRows (sym v) (1 : w300491 g) = fromRows (sym v') (1 : w300491 g) * j)
    (κ : ℂ) (w125360 : ∀ y, w864701 (sym v) y = κ * w864701 (sym v') (w154094 ℂ γ *ᵥ y)) (y : w768082 g → ℂ) :
    j *ᵥ w901389 (sym v) y = κ • w901389 (sym v') (w154094 ℂ γ *ᵥ y) := by
  set A := w154094 ℂ γ with hA
  set w121925 := Matrix.J (Fin g) ℂ with w380577
  let L : (w768082 g → ℂ) →L[ℂ] (w768082 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (w864701 (sym v')) (fderiv ℂ (w864701 (sym v')) (L y)) (L y) :=
    (w584458 w493922 hv' (L y)).differentiableAt.hasFDerivAt
  have w197245 : ∀ η, fderiv ℂ (w864701 (sym v)) y η = κ * fderiv ℂ (w864701 (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have w990265 : w864701 (sym v) = fun y => κ * (w864701 (sym v') ∘ L) y := funext fun y => w125360 y
    rw [w990265, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : w300491 g) *ᵥ w901389 (sym v) y + (w864701 (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : w300491 g) *ᵥ w901389 (sym v') (A *ᵥ y) +
    (w864701 (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : w121925 *ᵥ X = κ • (Aᵀ *ᵥ (w121925 *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := w197245 u
    rw [((w493922 g).2 v w573381 y).2.2.1 u, ((w493922 g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have w456038 : (w121925 *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (w121925 *ᵥ X) := dotProduct_comm _ _
    have w475049 : (κ • (Aᵀ *ᵥ (w121925 *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (w121925 *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [w456038, w475049]
    rw [← w380577, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have w611673 : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * w121925) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * w121925 * w121925 = -A := by rw [mul_assoc, w380577, J_squared, mul_neg, mul_one]
    have w066881 : A * w121925 * (Aᵀ * w121925) = -1 := by rw [← mul_assoc, hA, w380577, w985990, J_squared]
    rw [m1, w066881, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have w106157 : fromRows (sym v') (1 : w300491 g) *ᵥ (j *ᵥ w901389 (sym v) y) =
      fromRows (sym v') (1 : w300491 g) *ᵥ (κ • w901389 (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, w125360 y, mul_div_assoc] at w611673
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel w611673
  funext i
  have := congrFun w106157 (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem w668466 : w896874 := by
  intro w670872 w367541 w345179 w493922 w370417 g γ hγ v w573381
  obtain ⟨hden, hv', hP, -⟩ := (w367541 g).2.2.2 γ v w573381
  have hτ' : sym (w177209 γ v) = v089970 γ.1 (sym v) := ((w345179 g v).2 γ hden).2.1
  obtain ⟨κ, hκ, w775088⟩ := w553081 w670872 w493922 γ hγ (sym v) w573381
  rw [← hτ'] at w775088
  let L : (w768082 g → ℂ) →L[ℂ] (w768082 g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (w154094 ℂ γ))
  have hL : ∀ y, L y = w154094 ℂ γ *ᵥ y := fun y => rfl
  have w125360 : ∀ y, w864701 (sym v) y = κ * w864701 (sym (w177209 γ v)) (w154094 ℂ γ *ᵥ y) := by
    have h0 := w370417 (w768082 g) (fun y => w864701 (sym v) y - κ * w864701 (sym (w177209 γ v)) (L y))
      (fun y _ => (w584458 w493922 w573381 y).sub
        (analyticAt_const.mul ((w584458 w493922 hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (w775088 y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨w125360 y, w751527 w493922 γ w573381 hv' _ hP κ w125360 y⟩⟩

end w810138.w468798
