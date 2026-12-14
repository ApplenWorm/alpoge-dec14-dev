module
public import P.M78556
public import P.M78755

@[expose] public section

namespace w439130.v262029.v131027

open w387988 UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

private theorem w902400 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    w082244 ρ S φ x = ∑ g ∈ S, w849359 ρ g φ x := by
  simp [w082244, Finset.sum_apply]

open w162425 in
theorem w435933 : w999752 := by
  intro w171548 w263329 p n s k _ κ ρ S x w796932 hT hS hW
  obtain ⟨w267011, w354342⟩ := w171548 p n s k κ ρ w796932 hT hS hW
  choose f hf _ _ _ using w263329 p n s k κ ρ w796932 hT hS hW
  choose a b hab _ using w354342
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ S,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = w453003 κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * w082244 ρ S (w453003 κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
  have hη : ∀ τ : ℍ, ModularForm.eta τ ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  have w041002 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) τ =
      (p : ℂ) ^ 144 * (∑ z, c γ z * w453003 κ τ z) ^ 24 := by
    intro γ τ
    rw [ModularForm.SL_slash_apply, hg₀]
    have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
    have w619250 : w349535 κ s (γ • τ) = fun y => w849359 ρ
        (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
        (fun y => w453003 κ τ y * ModularForm.eta τ ^ s) y * denom γ τ ^ k := by
      funext y
      have h := w267011 γ τ y
      rw [ModularForm.SL_slash_apply] at h
      rw [show (fun y => w453003 κ τ y * ModularForm.eta τ ^ s) = w349535 κ s τ from rfl, ← h,
        _root_.zpow_neg, zpow_natCast]
      field_simp
    have hC : w082244 ρ S (w453003 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * w453003 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : w082244 ρ S (w453003 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          w082244 ρ S (w349535 κ s (γ • τ)) x := by
        rw [w902400, w902400, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (w917472 ρ h _ _ x).symm
      rw [L, w619250, w902400]
      simp_rw [w917472, w804761]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [w849359, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := w064428 γ τ
    have hw := w344183 hT
    have key : w082244 ρ S (w453003 κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * w453003 κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc w082244 ρ S (w453003 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = w082244 ρ S (w453003 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = w082244 ρ S (w453003 κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (w082244 ρ S (w453003 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * w453003 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * w453003 κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have w777271 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [w777271, _root_.zpow_neg, zpow_natCast]
    field_simp
  have w703197 : ∀ τ, w082244 ρ S (w453003 κ τ) x = ∑ z, c 1 z * w453003 κ τ z := by
    intro τ
    rw [w902400]
    simp only [hc, map_one, mul_one, w849359, Finset.sum_mul]
    exact Finset.sum_comm
  have w837318 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (p : ℂ) ^ 144 * (∑ z, c γ z * w453003 κ τ z) ^ 24 =
      Periodic.qParam p τ ^ n * (∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ) ^ 24 := by
    intro γ τ
    have hq : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have h2 : ∑ z, c γ z * w453003 κ τ z =
        Periodic.qParam (24 * p) τ ^ n * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hB]
      field_simp
    have h3 : ∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ = (p : ℂ) ^ 6 * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, h3, ← w492062]
    ring
  have w990265 : ∀ γ : SL(2, ℤ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) =
      (fun τ : ℍ => Periodic.qParam p τ ^ n) * (∑ z, ((p : ℂ) ^ 6 * c γ z) • B z) ^ 24 := by
    intro γ
    funext τ
    rw [w041002, w837318]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcR : ∀ γ z, (p : ℂ) ^ 6 * c γ z ∈ w012249 p := by
    intro γ z
    rw [hc, Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ => ?_
    rw [show (p : ℂ) ^ 6 = ∏ _i : Fin 3, (p : ℂ) ^ 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul],
      ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have w680366 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr
      fun w hw => by
      simp [ofComplex_apply_of_im_pos hw]
  have w747372 : ∀ z, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B z) := by
    intro z
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo (f z))
    have h2 : DifferentiableOn ℂ (fun w => ModularForm.eta w ^ s * Periodic.qParam (24 * p) w ^ n)
        {w : ℂ | 0 < w.im} := fun w hw =>
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow s).mul
        ((Periodic.differentiable_qParam w).pow n)).differentiableWithinAt
    refine (h1.div h2 fun w hw => mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hw))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _))).congr fun w hw => ?_
    have e1 := ModularForm.eta_ne_zero hw
    have e2 : Periodic.qParam (24 * p) w ≠ 0 := Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw, hB, hf, w349535]
    field_simp
  have hint : ∀ γ : SL(2, ℤ), w695762 p (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) := by
    intro γ
    rw [w990265 γ]
    have hq : w695762 p (fun τ : ℍ => Periodic.qParam p τ ^ n) :=
      w488575 (fun m => if m = n then 1 else 0)
        (fun m => by split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]) w680366 fun τ => by
          convert hasSum_ite_eq n (Periodic.qParam p τ ^ n) using 1
          funext m
          split_ifs with h <;> simp [h]
    have hBint : ∀ z, w695762 p (B z) := fun z =>
      w488575 (fun m => (b z m : ℂ)) (fun m => intCast_mem _ _) (w747372 z)
        fun τ => by rw [hB]; exact (hab z τ).2
    exact hq.mul ((w774030 _ _ fun z _ => (hBint z).smul (hcR γ z)).pow 23)
  have w424745 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₀ := by
    have e : g₀ = (fun τ : ℍ => Periodic.qParam p τ ^ n) *
        (∑ z, ((p : ℂ) ^ 6 * c 1 z) • B z) ^ 24 := by
      rw [← w990265 1]
      funext τ
      rw [w041002, hg₀, w703197]
    rw [e]
    exact w971120 w680366 (w230107 (w597010 _ _ _ w747372) 24)
  refine ⟨{ toFun := g₀
            slash_action_eq' := ?_
            holo' := w424745
            bdd_at_cusps' := fun hc' => ?_ }, hg₀, fun γ i => (hint γ).2.2 i⟩
  · intro A hA
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hγ' : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 := Gamma_mem'.mp hγ
    funext τ
    have e := w041002 γ τ
    rw [ModularForm.SL_slash] at e
    refine e.trans ?_
    rw [hg₀, w703197]
    simp only [hc, hγ', map_one]
  · rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    exact fun γ _ => (hint γ).2.1

end w439130.v262029.v131027
