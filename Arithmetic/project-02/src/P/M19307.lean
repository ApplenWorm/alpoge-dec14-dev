import P.M40050

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped Classical

namespace w472475

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w404825 (hM : w458836) (hA : w290944) (P : w877358 k F) {p u : F} (hp : P.v121985 p = 1)
    (hp0 : p ≠ 0) (h : P.v494659 0 (u - p⁻¹)) : P.v121985 u = -1 := by
  have hinv : P.v121985 p⁻¹ = -1 := by rw [P.w926864 hM hp0, hp]
  have w802658 : p⁻¹ ≠ 0 := inv_ne_zero hp0
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact w802658 (neg_eq_zero.mp h)
    · rw [P.v755959 hM, hinv] at h
      omega
  have h1 : P.v494659 (-1) u := by
    have := hA k F P (-1) _ _ (P.w826404 (by norm_num) h) (Or.inr hinv.ge : P.v494659 (-1) p⁻¹)
    rwa [sub_add_cancel] at this
  have h2 : ¬ P.v494659 0 u := by
    intro hu0
    have := P.w305260 hM hA hu0 h
    rw [sub_sub_cancel] at this
    rcases this with h | h
    · exact w802658 h
    · omega
  rcases h1 with h1 | h1
  · exact absurd h1 hu
  · have : ¬ 0 ≤ P.v121985 u := fun h' => h2 (Or.inr h')
    omega

end w472475

theorem w702329 : w373847 := by
  intro hL hC hA hS hK hD hM Ω F _ _ _ _ X
  obtain ⟨lift, -, -, -⟩ := hA Ω F X
  obtain ⟨θ, hθ⟩ := hK Ω F X
  refine ⟨lift, θ, hθ, fun d => ?_, fun hV y => ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := (lift d 0).exists
    constructor
    · intro h0
      by_cases hP : Nonempty (w877358 Ω F)
      · obtain ⟨y⟩ := hP
        obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 0 ha fun q hq => by
          rw [zero_mul]
          exact (hθ d a ha ⟨q, hq⟩).trans (by rw [h0]; rfl)
        refine ⟨a', ha', fun P => ?_⟩
        by_cases w595624 : P = y
        · subst w595624
          simpa using hy
        · exact hreg P w595624
      · exact ⟨a, ha, fun P => (hP ⟨P⟩).elim⟩
    · rintro ⟨a', ha', hreg⟩
      refine LinearMap.ext fun q => ?_
      rw [← hθ d a' ha' q, hS Ω F X d a' ∅ (fun P => P.v901826) 0 ha' ⟨by simp, fun P _ => hreg P⟩ q q.2]
      simp
  · have hz := y.w768506 hL.w477299
    obtain ⟨w081924, w239453, -⟩ := hC Ω F X y y.v901826 hz
    let φ : X.R 2 0 →ₗ[Ω] Ω :=
      { toFun := fun q => v325187 X 2 y.v901826 y 0 q
        map_add' := fun q q' => by
          simp only [v325187, Submodule.coe_add, add_div]
          exact w081924 0 _ _
        map_smul' := fun c q => by
          simp only [v325187, Submodule.coe_smul, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
          exact w239453 0 c _ }
    have : FiniteDimensional Ω (X.R 2 0) := hL.w581873 Ω F _
    have w734129 : (LinearMap.range θ).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v w573381 => Subtype.ext ?_
      rw [Submodule.mem_dualCoannihilator] at w573381
      exact hV v.1 v.2 fun d a ha => (hθ d a ha v).trans (w573381 (θ d) ⟨d, rfl⟩)
    have htop : LinearMap.range θ = ⊤ := by
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range θ)
      rwa [w734129, Submodule.dualAnnihilator_bot, eq_comm] at this
    obtain ⟨d, hd⟩ : φ ∈ LinearMap.range θ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 1 ha fun q hq => by
      rw [one_mul]
      exact (hθ d a ha ⟨q, hq⟩).trans (by rw [hd]; rfl)
    refine ⟨d, a', ha', w472475.w404825 hL.w633397 hL.w252861 y hz (y.w211839 hL.w477299) ?_,
      hreg⟩
    simpa using hy
  · intro j σ hj d d' hd q q' hq'
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', w099518⟩ := hM Ω F X ⟨j, σ, hj⟩ d d' a hd ha
    rw [← hθ d' a' ha' q', ← hθ d a ha q, hq']
    exact w099518 q.1 q.2 (hq' ▸ q'.2)

end w439130.w902588.v581810
