import P.M82318

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.Ab
open Matrix Complex Filter Topology w581521.w964983.P
open w964983 (v930430)
open v783488.w851393 (w206181)
variable {D : w063846} (K : w151962 D) (cn : w964983.w731612) (w109143 : N.w781405) (w040329 : w650551) (w648164 : w410158) {k : ℕ} {f g f' : w585939 D} {y : w295602 D.n ℝ}
  {β γ : w473129 D.n}

theorem w793145 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Φ : E → F} {a : E} (h : AnalyticAt ℂ Φ a) (i : Function.Injective (fderiv ℂ Φ a)) :
    ∃ Ψ : F → E, ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℂ Φ a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp a h.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  exact ⟨fun z => this.localInverse _ _ _ (L z), this.eventually_left_inverse⟩
theorem w999103 {c d : w773707 D} (h1 : c.σ = d.σ) (h2 : c.y = d.y) (h3 : c.y' = d.y') (h4 : c.h = d.h) (z : K.lam d ≠ 0)
    (h5 : K.lam c = K.lam d) : c = d := by
  obtain ⟨σ, y, y', h, s, o⟩ := c
  obtain ⟨σ₁, y₁, w206125, h₁, s₁, o₁⟩ := d
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain rfl : s = s₁ := mul_right_cancel₀ (right_ne_zero_of_mul z) h5
  rfl
theorem w303234 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v089970 γ⁻¹ (v089970 γ y) = y := by rw [← w963817, inv_mul_cancel, v834731]

section
include cn
theorem w681958 (h : γ ∈ D.w499190 3) (hy : y ∈ D.X) : w964983.v276258 D γ k (w964983.v276258 D β k f) y = w964983.v276258 D (β * γ) k f y := by
  rw [w964983.v276258, w964983.v276258, w964983.v276258, w963817, w099627, (w733844 cn (w206181 h) hy).2.1, mul_pow, div_div]
theorem w868073 (h : γ ∈ D.w499190 3) (hy : y ∈ D.X) : w964983.v276258 D γ⁻¹ k (w964983.v276258 D γ k f) y = f y := by
  rw [w681958 cn (inv_mem h) hy, mul_inv_cancel, w964983.v276258, v834731, show v930430 D 1 = 1 from w174642.B.w533388, w827375 cn hy, one_pow, div_one]
theorem w666471 (m : D.w387038 3 k f) (h : γ ∈ D.w499190 3) (hy : y ∈ D.X) : w964983.v276258 D γ k f y = f y :=
  (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (w733844 cn (w206181 h) hy).1))
end
include K w040329 in
theorem w113744 (h : γ ∈ D.w499190 3) (hy : y ∈ D.X) : v481252 D (v930430 D γ) y = v089970 γ y :=
  (w040329 D K _ (w611667 (w206181 h)).1 y hy _ ((w611667 (w206181 h)).2.2 y hy)).1

include w648164
theorem w399097 {c : w773707 D} (h : K.J c k f f') : K.J c k g f' ↔ f =ᶠ[𝓝[D.X] c.y] g := by
  obtain ⟨d, -, -, e, -, -, i⟩ := (w648164 D K c).2.2.2.2.2.2.1
  rw [i, ← e]
  exact ((w648164 D K d).2.2.2.1 _ _ _ ((i _ _ _).1 h)).2.2.2.1 g
include cn w040329
theorem w731930 (d : w773707 D) (h : γ ∈ D.w499190 3) : ∃ d' : w773707 D, d'.σ = d.σ ∧ d'.y' = d.y' ∧
    ∀ k f g, K.J d k (w964983.v276258 D γ k f) g → K.J d' k f g := by
  have m := w893910 (w206181 h) d.ok.1
  have a := w611667 (w206181 (inv_mem h))
  obtain ⟨t, t1, t2, w823203, w748634, w874698⟩ := (w648164 D K d).2.2.2.2.2.2.2.2.2 _ a.1 _ m _ (a.2.2 _ m)
  rw [w303234] at w823203
  obtain ⟨-, -, -, -, -, -, -, cm, w785338, -⟩ := w648164 D K t
  obtain ⟨u, u1, -, w991243, -, -, -, w886201⟩ := cm d w823203.symm
  refine ⟨u, by rw [u1, t1]; rfl, w991243, fun k f g j => w886201 _ _ _ _ (((w785338 t1).2 _ _ _).2 ⟨w823203 ▸ ((w648164 D K d).2.2.2.1 _ _ _ j).1,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) j⟩
  rw [w874698, one_pow, one_smul, w748634, w367446, w113744 K w040329 (inv_mem h) hx]
  exact (w868073 cn h hx).symm

include w109143
theorem w478088 (f670928 : w348088) (w368920 : w584885) {r : ℕ} {θ θ' : w295602 D.n ℝ → Fin r → ℂ} (B : w053045 3 k θ) {e : w427199 D.n ℝ} (w140793 : w705121 D e) {c d : w773707 D}
    (w707046 : K.w031389 c k θ θ') (hσ : d.σ = c.σ) (hy : d.y' = c.y') (w083718 : K.w031389 d k θ θ') : (∃ β ∈ D.w499190 3, d.y = v089970 β c.y) ∧
    ∀ β ∈ D.w499190 3, d.y = v089970 β c.y → K.lam d ^ k = K.lam c ^ k ∧
      c.h * (e.map ofReal).map c.σ = d.h * v930430 D β * (e.map ofReal).map c.σ ∧
        ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (w964983.v276258 D β (k * j) f) f' := by
  obtain ⟨I, inj, -⟩ := w368920 D K k r θ B d.y d.ok.1
  obtain ⟨⟨𝒯, b, -⟩, -, w357546, -⟩ := B
  obtain ⟨i, w674330, w399631, w514551, w532452, w760360, w852352⟩ := (w648164 D K d).2.2.2.2.2.2.1
  obtain ⟨t, t1, t2, w823203, w748634, -, w673434, w105799⟩ := (w648164 D K c).2.2.2.2.2.2.2.1 i (w399631.trans hy)
  have w735749 : t.σ = .refl ℂ := by rw [t1, w674330, hσ]; exact c.σ.self_trans_symm
  obtain ⟨-, -, -, -, -, -, -, cm, w785338, -⟩ := w648164 D K t
  obtain ⟨tr, w210497⟩ := w785338 w735749
  rw [t2, w823203, w514551] at tr w210497
  have ta := t.ok.2.2.1
  have hθ : ∀ᶠ x in 𝓝[D.X] c.y, θ x = (K.lam t ^ k / D.w825404 t.h x ^ k) • θ (v481252 D t.h x) :=
    (eventually_all.2 fun a => ((w210497 _ _ _).1 (w105799 _ _ _ _ (w707046 a) ((w852352 _ _ _).1 (w083718 a)))).2).mono fun x h => funext fun a =>
      (h a).trans (by simp only [w367446, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨m0, m1, w066881, -⟩ := w040329 D K t.h ta c.y c.ok.1 d.y tr
  have pr : Tendsto (fun x => (t.h, x)) (𝓝[D.X] c.y) (𝓝 t.h ×ˢ 𝓝[D.X] c.y) := tendsto_const_nhds.prodMk tendsto_id
  have mt : Tendsto (v481252 D t.h) (𝓝[D.X] c.y) (𝓝[D.X] d.y) := fun O hO => (pr.eventually (m1 O hO)).mono fun x h => (h ta).2
  have h0 := hθ.self_of_nhdsWithin c.ok.1
  rw [m0] at h0
  have s0 := left_ne_zero_of_smul (h0.symm.trans_ne (b.model.ne _ c.ok.1))
  refine ⟨(b.sep _ c.ok.1 _ d.ok.1).1 ⟨_, inv_ne_zero s0, by rw [h0, inv_smul_smul₀ s0]⟩, fun β hβ eβ => ?_⟩
  have a := w206181 hβ
  have law : ∀ x ∈ D.X, θ (v089970 β x) = D.w825404 (v930430 D β) x ^ k • θ x := fun x hx => funext fun l => (w357546 l).2 β hβ x hx
  have μ1 : D.w825404 (v930430 D β) c.y ^ k * (K.lam t ^ k / D.w825404 t.h c.y ^ k) = 1 := smul_left_injective ℂ (b.model.ne _ d.ok.1) (by
    beta_reduce
    rw [one_smul, mul_smul, ← h0, ← law _ c.ok.1, eβ])
  obtain ⟨Ψ, hΨ⟩ := w793145 (AnalyticAt.pi fun l => (analyticAt_fst.pow 1).mul (((w821142 K.tow122178 d.ok.1).1
    ((w648164 D K d).2.2.2.1 _ _ _ (w083718 (I l))).1).comp_of_eq analyticAt_snd rfl)) inj
  have cd := (K.w464246.2 _ d.ok.1).tendsto
  have T1 := (tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds (cd.comp (show Tendsto (v089970 β) (𝓝[D.X] c.y) (𝓝[D.X] d.y) from eβ ▸
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin fun x => w893910 a))
  have w074002 := (((w054161 K.tow122178 (w006277 cn (v930430 D β)).1 _ c.ok.1).tendsto.pow k).mul ((tendsto_const_nhds (x := K.lam t ^ k)).div
    ((w066881.comp pr).pow k) (pow_ne_zero k ((cn D).1 _ ta _ c.ok.1 _ tr).1))).prodMk_nhds (cd.comp mt)
  rw [μ1] at w074002
  have a' := w611667 (w206181 (inv_mem hβ))
  have fx := ((f670928 D e w140793).2.2.2 _ c.ok.1).2 (v930430 D β⁻¹ * t.h) ⟨by rw [det_mul]; exact a'.1.1.mul ta.1, L.w954675.mul a'.1.2 ta.2⟩ (by
    filter_upwards [T1.eventually hΨ, w074002.eventually hΨ, hθ, pr.eventually (m1 _ univ_mem), self_mem_nhdsWithin]
      with x e1 e2 w694113 w033666 hx
    have w033666 : N.w165337 D t.h x (v481252 D t.h x) := (w033666 ta).1
    have p1 := (K.bij.2 _ (w893910 a hx)).2.1
    have p2 := (K.bij.2 _ w033666.1).2.1
    have w574061 : K.cd (v481252 D t.h x) = K.cd (v089970 β x) := congrArg Prod.snd (e2.symm.trans ((congrArg Ψ (funext fun l => by
      change _ ^ 1 * θ (K.pt (K.cd (v481252 D t.h x))) (I l) = 1 ^ 1 * θ (K.pt (K.cd (v089970 β x))) (I l)
      rw [p1, p2, law x hx, w694113, pow_one, pow_one, one_mul]
      exact mul_assoc _ _ _)).trans e1))
    rw [p2.symm.trans ((congrArg K.pt w574061).trans p1)] at w033666
    have := ((((w109143 D).2.2 x hx).2.2.2 _ _ ta w033666).2.1 _ _ a'.1).1 (a'.2.2 _ w033666.1)
    rwa [w303234] at this)
  have he : t.h * e.map ofReal = v930430 D β * e.map ofReal := by
    conv_rhs => rw [← fx, ← mul_assoc, ← mul_assoc, show v930430 D β * v930430 D β⁻¹ = 1 from (w174642.B.w619373 β).1, one_mul]
  have hm := fun x hx => ((f670928 D e w140793).2.2.2 x hx).1 _ _ he
  rw [(hm _ c.ok.1).2, mul_div_cancel₀ _ (pow_ne_zero k (w733844 cn a c.ok.1).1)] at μ1
  have Λ : d.σ (K.lam t) * K.lam d = K.lam c := by rw [w673434, map_mul, w674330, RingEquiv.apply_symm_apply, mul_assoc, w760360, mul_one]
  have w601501 : ∀ A : w427199 D.n ℂ, (A.map d.σ.symm).map d.σ = A := fun A => Matrix.ext fun _ _ => d.σ.apply_symm_apply _
  have H : d.h * t.h.map d.σ = c.h := by rw [w748634, w532452, w674330, Matrix.map_mul, w601501, w601501, mul_nonsing_inv_cancel_left _ _ d.ok.2.2.1.1]
  refine ⟨by rw [← Λ, mul_pow, ← map_pow, μ1, map_one, one_mul], ?_, fun j f f' h => ?_⟩
  · rw [← H, ← hσ, mul_assoc, ← Matrix.map_mul, he, Matrix.map_mul, mul_assoc,
      show (v930430 D β).map d.σ = v930430 D β from Matrix.ext fun _ _ => map_intCast d.σ _]
  · obtain ⟨u, u1, w780697, w991243, u4, -, w287050, w886201⟩ := cm d (w823203.trans w514551).symm
    rw [← w999103 K (c := u) (d := c) (by rw [u1, w735749, hσ]; rfl) (w780697.trans t2) (w991243.trans hy) (u4.trans H) (w648164 D K c).1 (w287050.trans Λ)]
    refine w886201 _ _ _ _ ((w210497 _ _ _).2 ⟨((w648164 D K d).2.2.2.1 _ _ _ h).1, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) h
    rw [pow_mul, μ1, one_pow, one_smul, w367446, (hm x hx).1, (hm x hx).2, w113744 K w040329 hβ hx, w964983.v276258]

theorem w474483 (f670928 : w348088) (w368920 : w584885) : w747509 := fun D K k r θ B e c d θ' w140793 w707046 hσ hy w083718 => by
  obtain ⟨⟨β, h, b⟩, a⟩ := w478088 K cn w109143 w040329 w648164 f670928 w368920 B w140793 w707046 hσ hy w083718
  obtain ⟨a1, a2, a3⟩ := a β h b
  exact ⟨a1, β, h, b, a2, fun j f f' => ⟨a3 j f f', fun i => (w399097 K w648164 (((w478088 K cn w109143 w040329 w648164 f670928 w368920 B w140793 w083718 hσ.symm hy.symm w707046).2
    β⁻¹ (inv_mem h) (by rw [b, w303234])).2.2 j _ _ i)).2 (eventually_mem_nhdsWithin.mono fun x hx => w868073 cn h hx)⟩⟩

end w581521.w240050.Ab
