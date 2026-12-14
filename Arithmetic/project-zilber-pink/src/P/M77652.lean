import P.M85262
import P.M68241
import P.M45529

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix Complex Metric Filter Topology w581521.L w581521.Z.w384949
open w581521.w964983 (w379299)
open w581521.v783488 (w122178)
variable {D : w063846}

theorem w101089 {M κ : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Fintype κ] (S : Submodule ℂ M) {e : ℕ}
    (h : Module.finrank ℂ S = e) (Λ : M →ₗ[ℂ] κ → ℂ) (inj : ∀ ξ ∈ S, Λ ξ = 0 → ξ = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ ξ ∈ S, Λ ξ ∘ I = τ ∧ ‖Λ ξ‖ ≤ e * ‖τ‖ := by
  let b := (Module.finBasisOfFinrankEq ℂ S h).equivFun.symm
  have k : ∀ v, LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap) *ᵥ v = Λ (b v) := fun v => LinearMap.toMatrix'_mulVec _ v
  obtain ⟨I, hI⟩ := w581994 (LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap)) fun v z =>
    b.map_eq_zero_iff.1 (Subtype.ext (inj _ (b v).2 ((k v).symm.trans z)))
  refine ⟨I, fun τ => ?_⟩
  obtain ⟨v, a⟩ := hI τ
  rw [k] at a
  exact ⟨_, (b v).2, a⟩

theorem w412024 (c : w122178 D) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : w295602 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
    DifferentiableOn ℂ Φ (ball (v688623 1) ε) ∧ (∀ h ∈ ball (v688623 1) ε, ‖Φ h - c.cd D.y₀‖ ≤ K * ‖h - v688623 1‖) ∧
    (∀ Z, fderiv ℂ Φ (v688623 1) (v688623 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, w379299 D h → v688623 (h.map ofReal) ∈ ball (v688623 1) ε → c.pt (Φ (v688623 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := w964983.P.w350410 (D := D)
  obtain ⟨F, w459039, w367924⟩ := v783488.w309628.left c
  obtain ⟨Φ, w079063, w976041, k⟩ := w557745 D _ m0 _ m0
  replace w079063 : AnalyticAt ℂ Φ (v688623 1) := w079063
  have w456038 : ∀ᶠ g in 𝓝 (v688623 (1 : w427199 D.n ℂ)), N.v298013 D g → ∃ y ∈ Set.univ, N.w165337 D g D.y₀ y ∧ D.co D.y₀ y = Φ g := k _ univ_mem
  have w475049 : ∀ᶠ g in 𝓝 (v688623 (1 : w427199 D.n ℂ)), ∀ h, w379299 D h → v688623 (h.map ofReal) = g → F (Φ g) = c.cd (h *ᵥ D.y₀) := w456038.mono fun g a h r e => by
    subst e
    obtain ⟨y, -, w747348, w583709⟩ := a (w731153 r.1)
    rw [← w583709, w964983.Y.w341187 w747348]
    exact w367924 _ (r.2 _ m0)
  have a2 : AnalyticAt ℂ (fun g => F (Φ g)) (v688623 1) := (v783488.w690583.v957874 F _).comp w079063
  have e1 : F (Φ (v688623 1)) = c.cd D.y₀ := (w475049.self_of_nhds 1 ⟨N.w019269.w069774, fun y hy => by rwa [one_mulVec]⟩
    (congrArg v688623 (Matrix.map_one _ ofReal_zero ofReal_one))).trans (by rw [one_mulVec])
  obtain ⟨K, K0, hK⟩ := Asymptotics.isBigO_iff'.1 a2.differentiableAt.isBigO_sub
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (a2.eventually_analyticAt.and (hK.and w475049))
  refine ⟨fun g => F (Φ g), F ∘ₗ (D.pm D.y₀).mulVecLin, ε, K, ε0, K0, fun g hg => (hε g hg).1.differentiableAt.differentiableWithinAt,
    fun g hg => e1 ▸ (hε g hg).2.1, fun Z => ⟨?_, ?_⟩, fun h r hg => ?_⟩
  · have := ((LinearMap.toContinuousLinearMap F).hasFDerivAt.comp (v688623 1) w079063.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (· (v688623 (ad D.L ℂ Z))) this).trans (congrArg F (w976041 Z rfl))
  · obtain ⟨w, hw⟩ := v783488.w505966.v814383 c w764984 w926741 Z
    show c.B *ᵥ F (D.pm D.y₀ *ᵥ Z) = _
    rw [← hw, w459039]
  · exact (congrArg c.pt ((hε _ hg).2.2 h r rfl)).trans (c.bij.2 _ (r.2 _ m0)).2.1

theorem v387518 {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {n : ℕ} {δ K L ε r W : ℝ} {H A : E → w427199 n ℂ} (h : w889322 δ K H 1 A) (δ0 : 0 < δ) {Φ : (Fin n → Fin n → ℂ) → F} {v : F}
    (ε0 : 0 < ε) (w763331 : 0 < L) (d : DifferentiableOn ℂ Φ (ball (v688623 1) ε)) (l : ∀ g ∈ ball (v688623 1) ε, ‖Φ g - v‖ ≤ L * ‖g - v688623 1‖)
    {U : F → G} (w575353 : 0 < r) (u : DifferentiableOn ℂ U (ball v r)) (w492572 : 0 < W) (w247127 : δ⁻¹ ≤ W) (w187560 : 2 * K / δ * ε⁻¹ ≤ W)
    (w850106 : L * (2 * K / δ) * r⁻¹ ≤ W) : (∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ v688623 (H z) ∈ ball (v688623 1) ε ∧ Φ (v688623 (H z)) ∈ ball v r) ∧
      DifferentiableOn ℂ (fun z => U (Φ (v688623 (H z)))) (ball 0 W⁻¹) ∧
        ∀ w, fderiv ℂ (fun z => U (Φ (v688623 (H z)))) 0 w = fderiv ℂ U v (fderiv ℂ Φ (v688623 1) (v688623 (A w))) := by
  obtain ⟨f1, f2, w207706⟩ := h.v460242 δ0
  have s : ∀ {z : E} {k e : ℝ}, z ∈ ball (0 : E) W⁻¹ → 0 < e → k * e⁻¹ ≤ W → k * ‖z‖ < e := fun {z k e} hz e0 a => by
    rw [mul_inv_le_iff₀ e0] at a
    rw [mem_ball_zero_iff, ← mul_one W⁻¹, lt_inv_mul_iff₀ w492572] at hz
    exact (mul_le_mul_of_nonneg_right a (norm_nonneg z)).trans_lt (by rw [mul_right_comm]; exact mul_lt_of_lt_one_left e0 hz)
  have m : ∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ v688623 (H z) ∈ ball (v688623 1) ε ∧ Φ (v688623 (H z)) ∈ ball v r := fun z hz => by
    have a1 : ‖z‖ < δ := (one_mul _).symm.trans_lt (s hz δ0 (by rwa [one_mul]))
    have a2 := f2 z (mem_ball_zero_iff.2 a1)
    have a3 := mem_ball_iff_norm.2 (a2.trans_lt (s hz ε0 w187560))
    exact ⟨a1, a3, mem_ball_iff_norm.2 (((l _ a3).trans (mul_le_mul_of_nonneg_left a2 w763331.le)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (s hz w575353 w850106)))⟩
  refine ⟨m, u.comp (d.comp (f1.mono fun z hz => mem_ball_zero_iff.2 (m z hz).1) fun z hz => (m z hz).2.1) fun z hz => (m z hz).2.2,
    fun w => ?_⟩
  have e1 : v688623 1 = v688623 (H 0) := by rw [h.zero]
  have e2 : v = Φ (v688623 (H 0)) := by
    have := l _ (mem_ball_self ε0)
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    rw [← e1, this]
  have d1 := (f1.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt
  have d2 := (d.differentiableAt (ball_mem_nhds _ ε0)).hasFDerivAt
  have d3 := (u.differentiableAt (ball_mem_nhds _ w575353)).hasFDerivAt
  rw [← w207706]
  generalize fderiv ℂ U v = U' at d3 ⊢
  generalize fderiv ℂ Φ (v688623 1) = Φ' at d2 ⊢
  rw [e1] at d2
  rw [e2] at d3
  exact congrArg (· w) (HasFDerivAt.comp (f := fun z => Φ (v688623 (H z))) 0 d3 (HasFDerivAt.comp (f := fun z => v688623 (H z)) 0 d2 d1)).fderiv

theorem w658785 {N : ℕ} {U : (Fin N → ℂ) → Fin N → ℂ} {v : Fin N → ℂ} {E : ℝ} (w926895 : 1 ≤ E) (u : DifferentiableOn ℂ U (ball v E⁻¹))
    (b : ∀ z ∈ ball v E⁻¹, ‖U z‖ ≤ 3) (d : E⁻¹ ≤ ‖(fderiv ℂ U v).det‖) (w : Fin N → ℂ) :
    ‖w‖ ≤ E * (N * (N.factorial * (6 * E) ^ N) * ‖fderiv ℂ U v w‖) := by
  have w465394 : 0 < E := one_pos.trans_le w926895
  have s := w103319 (inv_pos.2 w465394) u b
  have k := w365147 (M := LinearMap.toMatrix' (fderiv ℂ U v).toLinearMap) (x := 6 * E) (by linarith) (fun i j =>
    (norm_le_pi_norm (fderiv ℂ U v (Pi.single j 1)) i).trans (((fderiv ℂ U v).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact s.trans_eq (by rw [div_inv_eq_mul]; norm_num)))) w
  rw [LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, Fintype.card_fin] at k
  rw [← inv_mul_le_iff₀ w465394]
  exact (mul_le_mul_of_nonneg_right d (norm_nonneg w)).trans k

end w581521.w209888.w417231
