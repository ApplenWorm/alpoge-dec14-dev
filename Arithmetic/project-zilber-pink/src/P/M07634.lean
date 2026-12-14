import P.M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w581521.v783488
open w810138.w468798 w228282.w468798

theorem w256227 : w813478 := by
  intro w721042 w929742 g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.w754461.ne
  have w002246 : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : w541248 g → w612121 g → ℂ := fun y p => U.x y (C.f p)
  have w807814 : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.w464246 (α u1) (C.sub w002246)) (C.f p)
  obtain ⟨ψ, w136307, hleft, hright⟩ := w929742 (w612121 g) φ (α u1) w807814 (C.w667821 (α u1) w002246)
  have w536362 : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.w754461.maps hu1
  let w005195 : (d1 ⊕ d2 → ℂ) → w612121 g → ℂ := fun w p => R.ξ w (C.f p)
  have w688506 : ∀ w ∈ R.D, AnalyticAt ℂ w005195 w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.w004171 w hw) (C.f p)
  have w967628 : ∀ u ∈ R.Δ, w005195 (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [w005195, φ, (R.val u hu).2.1]
  have w258534 : AnalyticOnNhd ℂ (fun w => (R.w656176 w).det) R.D :=
    ((w721042 ℂ _ R.D).2.2 _ R.w656176 R.w779332).1
  have w460799 : (R.w656176 (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, w591428.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ w002246).1)) (C.ne _ w002246).2
  let s : (d1 ⊕ d2 → ℂ) → w541248 g := fun w => ψ (w005195 w)
  have w000881 : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.w656176 w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto w005195 (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (w688506 _ hw1).continuousAt.tendsto
      rwa [w967628 u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      w136307.eventually_analyticAt.and
        (Filter.Eventually.and (w136307.continuousAt.preimage_mem_nhds
          (by rw [w536362]; exact C.isOpen.mem_nhds w002246)) hright)
    filter_upwards [R.w754461.w575932.mem_nhds hw1, hT.eventually hz,
      (w258534 _ hw1).continuousAt.eventually_ne w460799] with w w669210 hzw hd
    exact ⟨w669210, hzw.1.comp (w688506 w w669210), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 w000881
  have w440627 : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, w069016, hVo, w012497⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.w754461.w464246.continuousOn.isOpen_inter_preimage R.w754461.isOpen isOpen_ball
  have w870431 : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.w408794.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have w176806 : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    w656176 := R.w656176
    w754461 :=
      { w575932 := isOpen_ball
        conv := convex_ball _ _
        isOpen := w870431
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, w012497⟩
        w464246 := R.w754461.w464246.mono w176806
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.w754461.ind u (w176806 hu) }
    sub := w176806.trans R.sub
    w754151 := fun u hu => R.w754151 u (w176806 hu)
    w484214 := R.w484214.mono w440627
    w004171 := R.w004171.mono w440627
    w779332 := fun i j => (R.w779332 i j).mono w440627
    w395416 := fun p => by
      obtain ⟨P, hP0, w883164⟩ := R.w395416 p
      exact ⟨P, hP0, fun w hw => w883164 w (w440627 hw)⟩
    w228561 := fun w hw => R.w228561 w (w440627 hw)
    val := fun u hu => R.val u (w176806 hu)
    s := s
    w548328 := fun w hw => (hball w hw).2.1
    w086263 := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    w479701 := fun u hu => by
      show ψ (w005195 (a u)) = α u
      rw [w967628 u (w176806 hu)]
      exact w069016 hu.2 }⟩

end w581521.v783488
