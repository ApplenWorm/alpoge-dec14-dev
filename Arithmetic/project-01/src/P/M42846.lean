import P.M40825
import P.M10262
import P.M94056
import P.M53942
import P.M73764
import P.M83603
set_option autoImplicit false

namespace w249175.P.w461073
open CategoryTheory AlgebraicGeometry Filter Matrix w242173.K w595962 w595962.v834990 w595962.v274497

theorem v715385 {G : ℕ} {W : Matrix (Fin G) (Fin G) ℂ} (sg : w421579 W) : ∃ (π : V (Fin G) ≃L[ℝ] (Fin G → ℂ)) (Y : (Fin G → ℂ) → w529675 (Fin G) 4 → ℂ), Differentiable ℂ Y ∧
    (∀ b, w632358 W b ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ w632358 W b = s • Y (π b)) ∧ ∀ a, ∃ b, v779970 4 W a = w632358 W b := by
  obtain ⟨Λ, -, w420966⟩ := w239205.T.w532184 sg
  obtain ⟨π, hπ⟩ := sg.w867373
  have w165243 : ∀ v, w632358 W v = v821038 4 W v := fun v => _root_.funext (w791820 sg _)
  have w687516 : ∀ v, w632358 W v ≠ 0 := fun v => w971493 sg ⟨2, rfl⟩ four_ne_zero (((4 : ℕ) : ℝ) • v)
  exact ⟨π, w619250 4 W, w420966.diff, fun v => ⟨w687516 v, _, left_ne_zero_of_smul (((w165243 v).trans (sg.w176660 4 v)).symm.trans_ne (w687516 v)), ((w165243 v).trans (sg.w176660 4 v)).trans (by rw [hπ])⟩,
    fun a => ⟨((4 : ℕ) : ℝ)⁻¹ • a, congrArg (v779970 4 W) (smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero) a).symm⟩⟩

theorem v279909 {K : w186652} {A : w439130.w611278.w864268 K} {e : Q →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ w357067.w664428.w632472 (w691979 A) e} (t : w357067.w664428.w062698 (w691979 A) Ω j) :
    ∃ (L : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (q : (Fin g → ℂ) → Prop), Function.Surjective L ∧ (∀ᶠ w in residual _, q w) ∧
      ∀ a, q (L a) → ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (j a).v207258 ⁻¹ᵁ O := by
  obtain ⟨U, t₀, u, N, x, dt, hj⟩ := t.exp
  obtain ⟨π, hπ⟩ := t.sg.w867373
  have := w729349
  have := A.proper
  refine ⟨(N.mulVecLin.restrictScalars ℝ).comp π.toLinearEquiv.toLinearMap, _, Function.Surjective.comp (g := N.mulVec) (w249175.P.w078161.w020667 dt) π.surjective,
    gen A.toOver.hom (e.comp (algebraMap K Q)) (fun w => (u w).v207258) (fun P h => (x.surj (Additive.ofMul (Over.homMk P h))).imp fun w r => congrArg v790910.w300491.v207258 r)
      (fun w U s => v790910.ev (u w).v207258 U s) (fun w U s h => ?_) (fun U s => x.w499379 U s), fun a h => ?_⟩
  · exact (show v790910.ev (u w).v207258 U s = w249175.P.w963519.ev _ h s from dif_pos h).symm ▸ w249175.P.w963519.w584159 _ h s
  · rw [hj, ← hπ]
    exact h
end w249175.P.w461073

open w249175.P.w461073 w242173.K w595962 w595962.v274497 w439130.w611278.v274497 in
theorem w249175.P.w511153 (snd : w249175.w849985) (pl : w439130.w611278.w561494.w953830) : w249175.w696546 := by
  intro K _ A m c s f n n0 fr dep add eqn
  let _ := s.e.toAlgebra
  obtain ⟨χ, up, h1, h2, h3⟩ := snd K A m c s
  obtain ⟨π, Y, d, hY, hp⟩ := v715385 s.w457948.sg
  obtain ⟨L, q, w041028, hq, hL⟩ := v279909 s.emb.tr
  have := w729349
  obtain ⟨z, ⟨z0, w174531⟩, w277309⟩ := both (L.comp (χ.comp π.symm.toLinearEquiv.toLinearMap)) (w041028.comp (h2.comp π.symm.surjective))
    (v777704 w249175.Q (Y := fun z => Y z ∘ f) (fun i => differentiable_pi.1 d (f i)) fun P k h z => fr P k h fun a => by
      obtain ⟨b, e⟩ := hp a
      obtain ⟨-, r, -, e'⟩ := hY b
      rw [e, e']
      exact (w479638 h r (Y (π b) ∘ f)).trans (mul_eq_zero_of_right _ (z _))) hq
  obtain ⟨-, r, w575353, e⟩ := hY (π.symm z)
  rw [π.apply_symm_apply] at e
  obtain ⟨ξ, hξ⟩ := (pl K ℂ A (v929462 K)).2.2.1 (s.j (χ (π.symm z))) (hL _ w277309)
  have e' : v456095 (w632358 s.W) f (π.symm z) = fun i => (Y z ∘ f) (some i) / (Y z ∘ f) none := funext fun i =>
    (congrArg₂ (· / ·) (congrFun e _) (congrFun e _)).trans (mul_div_mul_left _ _ w575353)
  exact ⟨{
    p := w632358 s.W
    down := s.j.comp χ.toAddMonoidHom
    up := up
    f := f
    le := s.le
    ne := n0
    w569489 := fun b => (hY b).1
    down_up := h1
    w898501 := fun σ h => (h3 σ h).1
    w736079 := fun σ h => (h3 σ h).2.1
    w039551 := fun σ h => (h3 σ h).2.2.1
    w787028 := fun σ h => (h3 σ h).2.2.2
    w881236 := add
    dependent := dep
    equations := eqn
    w630204 := ⟨π.symm z, ξ, (congrFun e _).trans_ne (mul_ne_zero w575353 z0), e'.symm ▸ w174531, hξ⟩ }⟩
