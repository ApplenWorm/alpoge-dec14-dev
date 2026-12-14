import Mathlib
import P.M21610

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem w542619 {τ Δ : w300491 g} (hτ : τ ∈ w499241 g) (hΔ : Δ.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • Δ ∈ w499241 g := by
  have hq : ∀ᶠ t : ℂ in 𝓝 0, ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      0 < u ⬝ᵥ ((τ + t • Δ).map im *ᵥ u) := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hc : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ ((τ + p.1 • Δ).map im *ᵥ p.2) :=
      continuous_snd.dotProduct
        (((continuous_const.add (continuous_fst.smul continuous_const)).matrix_map
          continuous_im).matrix_mulVec continuous_snd)
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have h0 : 0 < u ⬝ᵥ ((τ + (0 : ℂ) • Δ).map im *ᵥ u) := by
      simpa using hτ.2.dotProduct_mulVec_pos hu0
    exact continuousAt_const.eventually_lt hc.continuousAt h0
  filter_upwards [hq] with t ht
  have hsym : (τ + t • Δ).IsSymm := hτ.1.add (hΔ.smul t)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsym.eq]
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have hpos := mul_pos hn (mul_pos hn (ht _ hu))
    have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [star_trivial, e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact hpos

theorem w580270 : w879315 := by
  intro g M 𝒯 hL X τ₀ m D Φ hX hC
  obtain rfl := hC.val
  have hmaps : Set.MapsTo (fun w i j => Φ w i j) D {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ w499241 g} :=
    fun w hw => hX (hC.w373349 ▸ Set.mem_image_of_mem Φ hw)
  refine ⟨fun u hu => hu.comp hC.w499379 hmaps, fun s hs => ?_⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  have hD : D ∈ 𝓝 (0 : Fin m → ℂ) := hC.op.mem_nhds hC.zero
  have w242663 : Φ 0 ∈ w499241 g := hmaps hC.zero
  set φ : (Fin m → ℂ) → Fin g → Fin g → ℂ := fun w i j => Φ w i j
  set φ' := fderiv ℂ φ 0
  have hφ : HasFDerivAt φ φ' 0 := ((hC.w499379 0 hC.zero).differentiableAt hD).hasFDerivAt
  let transp : (Fin g → Fin g → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => Fin g → ℂ) j)
  have hswap : φ' = transp.comp φ' := by
    refine hφ.unique ((transp.hasFDerivAt.comp 0 hφ).congr_of_eventuallyEq ?_)
    filter_upwards [hD] with w hw
    funext i j
    exact ((hX (hC.w373349 ▸ Set.mem_image_of_mem Φ hw) : Φ w ∈ w499241 g).1.apply i j).symm
  have hN : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i => w814753 M (Matrix.of τ) i)
      {τ | Matrix.of τ ∈ w499241 g} := differentiableOn_pi.2 hB.w499379
  obtain ⟨L, w812059⟩ : ∃ L, HasFDerivWithinAt (fun τ : Fin g → Fin g → ℂ => fun i => w814753 M (Matrix.of τ) i)
      L {τ | Matrix.of τ ∈ w499241 g} (φ 0) := ⟨_, (hN _ w242663).hasFDerivWithinAt⟩
  have hG : HasFDerivAt (fun w => w814753 M (Φ w)) (L.comp φ') 0 :=
    w812059.comp_hasFDerivAt 0 hφ (eventually_of_mem hD hmaps)
  let w714724 : (Fin (m + 1) → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hG' : HasFDerivAt (fun w => w814753 M (Φ w)) (L.comp φ') (w714724 0) := by rwa [map_zero]
  have hF := ((hasFDerivAt_apply (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add s).smul
    (hG'.comp (0 : Fin (m + 1) → ℂ) w714724.hasFDerivAt)
  have hF' : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (s + w 0) • w814753 M (Φ (Fin.tail w)))
      ((s + (0 : Fin (m + 1) → ℂ) 0) • (L.comp φ').comp w714724 +
        (ContinuousLinearMap.proj 0).smulRight (w814753 M (Φ (w714724 0)))) 0 := hF
  rw [hF'.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hwi : ∀ i, s * L (φ' (w714724 w)) i + w 0 * w814753 M (Φ 0) i = 0 := by
    intro i
    have := congrFun hw i
    simpa [w714724, map_zero] using this
  set Δ' : Fin g → Fin g → ℂ := φ' (w714724 w)
  have hsym : (Matrix.of Δ').IsSymm := by
    ext i j
    exact (congrArg (fun F : (Fin m → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) => F (w714724 w) i j) hswap).symm
  have w706694 : HasDerivAt (fun t : ℂ => φ 0 + t • Δ') Δ' 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ').const_add (φ 0)
  have w000881 : ∀ᶠ t : ℂ in 𝓝 0, φ 0 + t • Δ' ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ w499241 g} :=
    w542619 w242663 hsym
  have w245676 : HasFDerivWithinAt (fun τ : Fin g → Fin g → ℂ => fun i => w814753 M (Matrix.of τ) i)
      L {τ | Matrix.of τ ∈ w499241 g} ((fun t : ℂ => φ 0 + t • Δ') 0) := by simpa using w812059
  have w197245 := w245676.comp_hasDerivAt 0 w706694 w000881
  have hΔ : Matrix.of Δ' = 0 := by
    refine hB.w729444 (Φ 0) w242663 (Matrix.of Δ') (-w 0 / s) hsym fun i => ?_
    have hi := (hasDerivAt_pi.1 w197245 i).deriv
    have hL : L Δ' i = -w 0 / s * w814753 M (Φ 0) i := by
      rw [div_mul_eq_mul_div, eq_div_iff hs]
      linear_combination hwi i
    exact hi.trans hL
  have w573381 : w714724 w = 0 := hC.w729444 (hΔ.trans (map_zero φ').symm)
  have hw0 : w 0 = 0 := by
    obtain ⟨T, hT, w713276⟩ := hB.w344779 _ w242663
    obtain ⟨i, w941877⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    have h := hwi i
    rw [show Δ' = 0 from hΔ, map_zero, Pi.zero_apply, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.1 w713276 i w941877)
  funext k
  refine Fin.cases hw0 (fun k => ?_) k
  exact congrFun w573381 k

end w810138
