import Mathlib
import P.M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P

open Filter Topology

noncomputable section

namespace w686204

def w401006 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : v129527 := ⟨((g : ℂ → ℂ) : w400965), g, hg, rfl⟩

theorem w638082 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : v688623 (w401006 g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (w559492 (w401006 g hg))

theorem w306671 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (w401006 g hg) = g 0 := rfl

theorem w891997 (f : v129527) : ev f = v688623 f 0 := by
  show Germ.valueRingHom (f : w400965) = v688623 f 0
  rw [← w559492 f]
  rfl

theorem v153612 (f : v129527) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ v688623 f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := w689626 f
  exact ⟨g, hg, h, by rw [w891997]; exact h.eq_of_nhds.symm⟩

theorem w939827 (f : v129527) (h : v688623 f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← w559492 f]
  exact Germ.coe_eq.mpr h

theorem w785738 (f : v129527) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : v688623 f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply w939827
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem w991199 (e : ℕ+) (y : v129527) : v688623 (w444202 e y) =ᶠ[𝓝 0] fun s => v688623 y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [w559492]
  show w426589 e (y : w400965) = _
  rw [← w559492 y]
  rfl

theorem w075565 (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem w916815 (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem v263823 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem w418102 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := w075565 k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, w731111⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := w731111.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := v263823 _ (w916815 w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually w731111] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem w314361 (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (w713276 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, w382363⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr w713276
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := w382363.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, w573381, w961853, w865778⟩ := v263823 u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul w573381, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul w573381.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using w961853
  · filter_upwards [w382363] with s hs
    rw [hs, mul_pow, w865778 s]
    simp only [sub_zero, smul_eq_mul]

theorem v290977 (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem w298037 (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (w586492 : g 0 = 0) (w713276 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, w152520, w830699, w386711⟩ := w314361 h hh h0 w713276
  obtain ⟨G, hG, w736210, hHG⟩ := v290977 H hH w152520 w830699
  obtain ⟨y, hy, hy0, w286368⟩ := w418102 g hg w586492 n hn
  have w312585 : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have w884677 : G (y 0) = 0 := by rw [hy0, w736210]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), w312585, w884677, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have w232560 : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := w312585.continuousAt.tendsto
    rwa [w884677] at h1
  filter_upwards [w232560.eventually w386711, hyT.eventually hHG, w286368] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end w686204

theorem w365976 : w551113 := by
  intro h y w713276 w000881 w525005
  obtain ⟨h', hh', hfh, w767044⟩ := w686204.v153612 h
  obtain ⟨y', hy', hfy, hy0⟩ := w686204.v153612 y
  obtain ⟨m, ψ, hψ, w774950, hcomp⟩ := w686204.w298037 h' y' hh' hy' (w767044.trans w000881)
    (hy0.trans w525005) (w686204.w785738 h w713276 h' hfh)
  refine ⟨m, w686204.w401006 ψ hψ, (w686204.w306671 ψ hψ).trans w774950, ?_⟩
  have w525059 := w686204.w638082 ψ hψ
  have hT : Tendsto (v688623 (w686204.w401006 ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' w525059.symm hψ.continuousAt.tendsto
    rwa [w774950] at h1
  filter_upwards [hT.eventually hfh, w525059, hcomp, w686204.w991199 m y,
    (w686204.w075565 (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end w099071.P
