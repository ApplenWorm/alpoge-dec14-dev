import Mathlib
import P.M20025
import P.M45529
import P.M15518
import P.M78420
import P.M90307
import P.M86458

set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open Matrix MvPolynomial Filter Topology

section w860696
variable {D : w063846}

theorem w712545 (ch : v783488.w122178 D) {y : w295602 D.n ℝ} (hy : y ∈ D.X) {w : Fin ch.N → ℂ} {s : ℂ} (h : ch.cd y + s • w ∈ ch.Ω) :
    Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) = ch.pt (ch.cd y + s • w) := by
  have e : D.co D.y₀ y + s • (ch.B *ᵥ w) = D.co D.y₀ (ch.pt (ch.cd y + s • w)) := by
    rw [v783488.w309628.w929001 ch h, mulVec_add, mulVec_smul, (ch.bij.2 y hy).2.2]
  have hx := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) ⟨_, (ch.bij.1 _ h).1, e.symm⟩
  set x := Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) with w099048
  have h1 : ch.B *ᵥ ch.cd x = ch.B *ᵥ (ch.cd y + s • w) := by
    rw [(ch.bij.2 x hx.1).2.2, hx.2, e, v783488.w309628.w929001 ch h]
  have h2 := ch.op.2.2.2.1 h1
  rw [← (ch.bij.2 x hx.1).2.1, h2]

theorem w994481 (ch : v783488.w122178 D) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) (f : w295602 D.n ℝ → ℂ) :
    W.v592540 D (ch.B *ᵥ w) f y = deriv (fun s : ℂ => f (ch.pt (ch.cd y + s • w))) 0 := by
  unfold W.v592540
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun s : ℂ => ch.cd y + s • w) 0 := by fun_prop
  have h0 : ch.Ω ∈ 𝓝 ((fun s : ℂ => ch.cd y + s • w) 0) := by
    simpa using ch.op.1.mem_nhds (ch.bij.2 y hy).1
  filter_upwards [hc.preimage_mem_nhds h0] with s hs
  rw [w712545 ch hy hs]

theorem w172729 {N : ℕ} {F : (Fin N → ℂ) → ℂ} {u : Fin N → ℂ} (hF : DifferentiableAt ℂ F u) (w : Fin N → ℂ) :
    deriv (fun s : ℂ => F (u + s • w)) 0 = fderiv ℂ F u w := by
  have hl : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF' : HasFDerivAt F (fderiv ℂ F u) ((fun s : ℂ => u + s • w) 0) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).deriv

theorem w966316 (ch : v783488.w122178 D) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) {f : w295602 D.n ℝ → ℂ}
    (hf : DifferentiableAt ℂ (fun v => f (ch.pt v)) (ch.cd y)) :
    W.v592540 D (ch.B *ᵥ w) f y = fderiv ℂ (fun v => f (ch.pt v)) (ch.cd y) w := by
  rw [w994481 ch hy]; exact w172729 hf w

theorem w852555 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) {β : Fin (W.v426578 D) → w295602 D.n ℂ} (hβ : W.w053045 D β) :
    ∃ ω : Fin (W.v426578 D) → Fin ch.N → ℂ, ∀ a, ch.B *ᵥ ω a = β a :=
  ⟨fun a => (v783488.w505966.v814383 ch hc ce (β a)).choose, fun a => (v783488.w505966.v814383 ch hc ce (β a)).choose_spec.trans (hβ.2 a)⟩

theorem w884167 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) (w088230 : w228282.w468798.w005369) {β : Fin (W.v426578 D) → w295602 D.n ℂ}
    (hβ : W.w053045 D β) (a : Fin (W.v426578 D)) (f g : w295602 D.n ℝ → ℂ) (κ : ℂ) (hf : D.w750543 f) (hg : D.w750543 g) :
    D.w750543 (W.v592540 D (β a) f) ∧ ∀ y ∈ D.X, W.v592540 D (β a) (f * g) y = f y * W.v592540 D (β a) g y + g y * W.v592540 D (β a) f y ∧
      ∀ u, Set.EqOn u (κ • f + g) D.X → W.v592540 D (β a) u y = κ * W.v592540 D (β a) f y + W.v592540 D (β a) g y := by
  obtain ⟨ω, hω⟩ := w852555 ch hc ce hβ
  have w975834 := (v783488.w309628.w499379 ch w088230 f).1 hf
  have w412269 := (v783488.w309628.w499379 ch w088230 g).1 hg
  rw [← hω a]
  refine ⟨(v783488.w309628.w499379 ch w088230 _).2 ?_, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · have e : Set.EqOn (fun v => fderiv ℂ (fun v => f (ch.pt v)) v (ω a))
        (fun v => W.v592540 D (ch.B *ᵥ ω a) f (ch.pt v)) ch.Ω := fun v w573381 => by
      have hv' := ch.bij.1 v w573381
      dsimp only
      rw [w966316 ch hv'.1 (ω a) (by rw [hv'.2]; exact (w975834 v w573381).differentiableAt), hv'.2]
    exact (analyticOnNhd_congr ch.op.1 e).1
      (fun v m => ((ContinuousLinearMap.apply ℂ ℂ (ω a)).analyticAt _).comp (w975834.fderiv v m))
  · have hfy := w975834 _ (ch.bij.2 y hy).1
    have hgy := w412269 _ (ch.bij.2 y hy).1
    rw [w966316 ch hy _ (f := f * g) (hfy.mul hgy).differentiableAt, w966316 ch hy _ hgy.differentiableAt,
      w966316 ch hy _ hfy.differentiableAt,
      show (fun v => (f * g) (ch.pt v)) = (fun v => f (ch.pt v)) * (fun v => g (ch.pt v)) from rfl,
      (hfy.differentiableAt.hasFDerivAt.mul hgy.differentiableAt.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, (ch.bij.2 y hy).2.1]
  · have hfy := w975834 _ (ch.bij.2 y hy).1
    have hgy := w412269 _ (ch.bij.2 y hy).1
    have hU : (fun v => u (ch.pt v)) =ᶠ[𝓝 (ch.cd y)] fun v => κ * f (ch.pt v) + g (ch.pt v) := by
      filter_upwards [ch.op.1.mem_nhds (ch.bij.2 y hy).1] with v w573381
      rw [hu (ch.bij.1 v w573381).1]; rfl
    have hd := (hfy.differentiableAt.hasFDerivAt.const_mul κ).add hgy.differentiableAt.hasFDerivAt
    have hU' := hd.congr_of_eventuallyEq hU
    rw [w966316 ch hy _ (f := u) hU'.differentiableAt, hU'.fderiv, w966316 ch hy _ hfy.differentiableAt,
      w966316 ch hy _ hgy.differentiableAt]
    simp [smul_eq_mul]

theorem w189521 {ξ : w295602 D.n ℂ} (h : D.w046811 D.y₀ *ᵥ ξ = -Complex.I • ξ) :
    ad D.L ℝ D.y₀ *ᵥ v783488.w851393.w567187 D.n ξ = v783488.w851393.w936059 D.n ξ ∧ ad D.L ℝ D.y₀ *ᵥ v783488.w851393.w936059 D.n ξ = -v783488.w851393.w567187 D.n ξ := by
  have e := v783488.w851393.w995578 ξ
  set a := v783488.w851393.w567187 D.n ξ
  set b := v783488.w851393.w936059 D.n ξ
  have h1 : D.w046811 D.y₀ *ᵥ ξ = v337716 (ad D.L ℝ D.y₀ *ᵥ a) + Complex.I • v337716 (ad D.L ℝ D.y₀ *ᵥ b) := by
    conv_lhs => rw [e]
    rw [mulVec_add, mulVec_smul, w063846.w046811, v783488.w851393.w362187, v783488.w851393.w362187]
  have h2 : -Complex.I • ξ = v337716 b + Complex.I • v337716 (-a) := by
    conv_lhs => rw [e]
    ext j
    simp only [v337716, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(b j : ℂ)) * Complex.I_mul_I
  rw [h, h2] at h1
  have r1 := congrArg (v783488.w851393.w567187 D.n) h1
  have r2 := congrArg (v783488.w851393.w936059 D.n) h1
  rw [v783488.w851393.w419120, v783488.w851393.w419120] at r1
  rw [v783488.w851393.w168872, v783488.w851393.w168872] at r2
  exact ⟨r1.symm, by rw [← r2]⟩

theorem w903005 (ch : v783488.w122178 D) : 2 * ch.N ≤ (ad D.L ℝ D.y₀).rank := by
  let φ : (Fin ch.N → ℂ) →ₗ[ℝ] w295602 D.n ℝ := v783488.w851393.w567187 D.n ∘ₗ (ch.B.mulVecLin.restrictScalars ℝ)
  have hφ : ∀ u, φ u = v783488.w851393.w567187 D.n (ch.B *ᵥ u) := fun u => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    obtain ⟨h1, -⟩ := w189521 (v783488.w505966.w085891 ch u)
    rw [hu, mulVec_zero] at h1
    have e := v783488.w851393.w995578 (ch.B *ᵥ u)
    rw [hu, ← h1] at e
    apply ch.op.2.2.2.1
    rw [e, mulVec_zero]
    ext j; simp [v337716]
  have hle : LinearMap.range φ ≤ LinearMap.range (ad D.L ℝ D.y₀).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2⟩ := w189521 (v783488.w505966.w085891 ch u)
    exact ⟨-v783488.w851393.w936059 D.n (ch.B *ᵥ u), by rw [Matrix.mulVecLin_apply, mulVec_neg, h2, neg_neg]; rfl⟩
  have := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact this

theorem w416108 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) {β : Fin (W.v426578 D) → w295602 D.n ℂ} (hβ : W.w053045 D β)
    {ω : Fin (W.v426578 D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) : LinearIndependent ℂ ω ∧ W.v426578 D = ch.N := by
  have li : LinearIndependent ℂ ω := by
    refine LinearIndependent.of_comp ch.B.mulVecLin ?_
    have : ch.B.mulVecLin ∘ ω = β := funext fun a => hω a
    rw [this]; exact hβ.1
  refine ⟨li, le_antisymm ?_ ?_⟩
  · simpa using li.fintype_card_le_finrank
  · have := w903005 ch
    change ch.N ≤ (ad D.L ℝ D.y₀).rank / 2
    omega

theorem w274246 {m N : ℕ} (x x' t : Fin (m + 1) → ℂ) (l l' : Fin (m + 1) → (Fin N → ℂ) →L[ℂ] ℂ)
    (ω : Fin m → Fin N → ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (μ : (Fin N → ℂ) →L[ℂ] ℂ)
    (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) (hx : ∀ r, x' r = t r * x r)
    (hl : ∀ r u, l' r (A u) = t r * (l r u + x r * μ u)) (hC : ∀ a, A (∑ b, C b a • ω b) = ω a) :
    (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (∏ r, t r) * (of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det * C.det := by
  have key : (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal t * ((of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        v783488.w505966.w683382 1 (fun q => ∑ b, μ (ω b) * C b q) C) := by
    ext r j
    rw [diagonal_mul, mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) j
    · simp [v783488.w505966.w683382, hx]
    · simp only [v783488.w505966.w683382, of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← hC q, hl]
      simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [key, det_mul, det_mul, det_diagonal, v783488.w505966.w686464, one_mul]
  ring

theorem w281648 (γ : w473129 D.n) : w174642.B.w656176 ℂ γ = γ.1.map (Int.cast : ℤ → ℂ) := rfl

theorem w487670 (ch : v783488.w122178 D) (γ : w473129 D.n) {v : Fin ch.N → ℂ} (h : v ∈ ch.Ω) :
    AnalyticAt ℂ (fun v => D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v)) v := by
  have a : v783488.w690583.w841018 ℂ (fun v => ad D.L ℂ (ch.B *ᵥ v)) v := .ad D.L (v783488.w690583.v957874 ch.B.mulVecLin v)
  refine (((((v783488.w690583.w841018.const (D.v132842 D.y₀ * w174642.B.w656176 ℂ γ)).mul (((v783488.w690583.w841018.const 1).add a).add
    (a.v728589.smul (2 : ℂ)⁻¹))).mul (.const (D.v132842 D.y₀))).add (.const (1 - D.v132842 D.y₀))).det.congr
      ((ch.op.1.eventually_mem h).mono fun x hx => ?_))
  beta_reduce
  rw [w063846.w825404, v783488.w309628.w929001 ch hx, w063846.e2]

theorem w249303 {J : ℂ} (w513829 : J ≠ 0) (m : ℕ) : (m : ℂ) * J ^ (m - 1) = J ^ m * ((m : ℂ) / J) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem w756648 (ch : v783488.w122178 D) {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ) {v : Fin ch.N → ℂ} (w573381 : v ∈ ch.Ω)
    {G : (Fin ch.N → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G ch.Ω) (m : ℕ)
    (w723505 : ∀ u ∈ ch.Ω, G (ch.cd (v089970 γ (ch.pt u))) = D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt u) ^ m * G u) (u : Fin ch.N → ℂ) :
    fderiv ℂ G (ch.cd (v089970 γ (ch.pt v))) (fderiv ℂ (fun v => ch.cd (v089970 γ (ch.pt v))) v u) =
      D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v) ^ m * fderiv ℂ G v u +
        G v * ((m : ℂ) * D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v) ^ (m - 1)) * fderiv ℂ (fun v => D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v)) v u := by
  have m1 := (ch.bij.2 _ (v783488.w851393.w893910 g (ch.bij.1 v w573381).1)).1
  have w513829 := w487670 ch γ w573381
  have e := (HasFDerivAt.comp (g := G) (f := fun v => ch.cd (v089970 γ (ch.pt v))) v
    (hG _ m1).differentiableAt.hasFDerivAt (ch.w499379 γ g v w573381).differentiableAt.hasFDerivAt).unique
      (((w513829.differentiableAt.hasFDerivAt.pow m).mul (hG v w573381).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        ((ch.op.1.eventually_mem w573381).mono fun x hx => w723505 x hx))
  have := congrArg (· u) e
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  rw [this]; ring

theorem w479684 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) {β : Fin (W.v426578 D) → w295602 D.n ℂ} (hβ : W.w053045 D β)
    {ω : Fin (W.v426578 D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ)
    {v : Fin ch.N → ℂ} (w573381 : v ∈ ch.Ω) :
    ∃ C : Matrix (Fin (W.v426578 D)) (Fin (W.v426578 D)) ℂ,
      (∀ a, fderiv ℂ (fun v => ch.cd (v089970 γ (ch.pt v))) v (∑ b, C b a • ω b) = ω a) ∧
        C.det = D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v) := by
  obtain ⟨li, hN⟩ := w416108 ch hc ce hβ hω
  let w518088 : (Fin (W.v426578 D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective w518088 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj
  let e : (Fin (W.v426578 D) → ℂ) ≃ₗ[ℂ] (Fin ch.N → ℂ) := LinearEquiv.ofBijective w518088 ⟨inj, surj⟩
  have he : ∀ u, e u = ∑ b, u b • ω b := fun u => by
    show Fintype.linearCombination ℂ ω u = _
    rw [Fintype.linearCombination_apply]
  set A := fderiv ℂ (fun v => ch.cd (v089970 γ (ch.pt v))) v with hA
  have j := v783488.w505966.v511422 ch hc ce w573381 g
  rw [LinearMap.det_toMatrix'] at j
  have hd : LinearMap.det (A : (Fin ch.N → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ)) ≠ 0 := right_ne_zero_of_mul_eq_one j
  let w761373 := LinearMap.equivOfDetNeZero _ hd
  have w190548 : ∀ z, A z = w761373 z := fun z => rfl
  let w056596 : (Fin (W.v426578 D) → ℂ) →ₗ[ℂ] (Fin (W.v426578 D) → ℂ) :=
    (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (w761373.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (e : (Fin (W.v426578 D) → ℂ) →ₗ[ℂ] _)
  refine ⟨LinearMap.toMatrix' w056596, fun a => ?_, ?_⟩
  · have h0 : e (Pi.single a 1) = ω a := by
      rw [he]; simp [Pi.single_apply]
    have h1 := he (w056596 (Pi.single a 1))
    simp only [LinearMap.toMatrix'_apply]
    rw [← h1, w190548]
    simp [w056596, h0]
  · have w144644 : w056596 = (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (w761373.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ
        (e.symm.symm : (Fin (W.v426578 D) → ℂ) →ₗ[ℂ] _) := by rw [LinearEquiv.symm_symm]
    rw [LinearMap.det_toMatrix', w144644, LinearMap.det_conj, LinearEquiv.det_coe_symm]
    exact (eq_inv_of_mul_eq_one_left j).symm

theorem w513332 (ch : v783488.w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) (fr : Lie.w846000) (w088230 : w228282.w468798.w005369)
    {β : Fin (W.v426578 D) → w295602 D.n ℂ} (hβ : W.w053045 D β) (Γ : Subgroup (w473129 D.n)) (hΓ : Γ ≤ D.w499190 3) (w k : ℕ)
    (s : w295602 D.n ℝ → Fin (W.v426578 D + 1) → ℂ) (f : w295602 D.n ℝ → ℂ) (i : Fin (W.v426578 D + 1))
    (hs : ∀ j, w209888.w212964 D Γ w (s · j)) (hf : w209888.w212964 D Γ (w * k) f) :
    w209888.w212964 D Γ (w * (k + W.v426578 D) + 1) (fun y => ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.v592540 D (β a) (s · j) y :
      Fin (W.v426578 D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.v592540 D (β a) f y)).det) := by
  obtain ⟨ω, hω⟩ := w852555 ch hc ce hβ
  let G : Fin (W.v426578 D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then f (ch.pt u) else s (ch.pt u) r
  let X : Fin (W.v426578 D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then (k : ℂ) * G r u else G r u
  have w498175 : G i = fun u => f (ch.pt u) := funext fun u => if_pos rfl
  have w793207 : ∀ r, r ≠ i → G r = fun u => s (ch.pt u) r := fun r h => funext fun u => if_neg h
  have w118007 : ∀ r, AnalyticOnNhd ℂ (G r) ch.Ω := fun r => by
    by_cases h : r = i
    · subst h; rw [w498175]; exact (v783488.w309628.w499379 ch w088230 _).1 hf.1.1
    · rw [w793207 r h]; exact (v783488.w309628.w499379 ch w088230 (s · r)).1 (hs r).1.1
  have w841431 : ∀ y ∈ D.X, ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.v592540 D (β a) (s · j) y :
      Fin (W.v426578 D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.v592540 D (β a) f y)).det =
      (of fun r => Fin.cons (X r (ch.cd y)) fun a => fderiv ℂ (G r) (ch.cd y) (ω a) :
        Matrix (Fin (W.v426578 D + 1)) (Fin (W.v426578 D + 1)) ℂ).det := by
    intro y hy
    have w924030 := (ch.bij.2 y hy).1
    congr 1
    ext r l
    rw [updateRow_apply]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, w498175, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, w966316 ch hy _ (f := f) ((w118007 r _ w924030).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun w498175 u).symm)), w498175]
    · rw [if_neg h]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, w793207 r h, h, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, w966316 ch hy _ (f := (s · r)) ((w118007 r _ w924030).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun (w793207 r h) u).symm)), w793207 r h]
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · obtain ⟨𝓗, h1, h2, -, -⟩ := v783488.w309628.v144078 hc ce fr w088230 D ch
    have m : ∀ r, G r ∈ 𝓗 := fun r => by
      refine (h1 _).2 ?_
      by_cases h : r = i
      · subst h; rw [w498175]
        exact v783488.w505966.w887782 hf.1 fun y hy => congrArg f (ch.bij.2 y hy).2.1
      · rw [w793207 r h]
        exact v783488.w505966.w887782 (hs r).1 fun y hy => congrArg (s · r) (ch.bij.2 y hy).2.1
    let w588913 : Matrix (Fin (W.v426578 D + 1)) (Fin (W.v426578 D + 1)) 𝓗 := of fun r =>
      Fin.cons (if r = i then (k : 𝓗) * ⟨G r, m r⟩ else ⟨G r, m r⟩) fun a => ⟨fun u => fderiv ℂ (G r) u (ω a), h2 _ (m r) (ω a)⟩
    refine v783488.w505966.w887782 ((h1 _).1 w588913.det.2) fun y hy => ?_
    rw [w841431 y hy]
    refine Eq.trans (congrArg det (Matrix.ext fun r l => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (ch.cd y)).comp 𝓗.val.toRingHom) w588913).symm
    refine Fin.cases ?_ (fun a => rfl) l
    by_cases h : r = i
    · simp [w588913, X, h]
    · simp [w588913, X, h]
  · have g := v783488.w851393.w206181 (hΓ hγ)
    obtain ⟨v, w573381, rfl⟩ : ∃ v ∈ ch.Ω, ch.pt v = y := ⟨_, (ch.bij.2 y hy).1, (ch.bij.2 y hy).2.1⟩
    have hy' := (ch.bij.1 v w573381).1
    have m1 := v783488.w851393.w893910 g hy'
    have w632629 : D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v) ≠ 0 := left_ne_zero_of_mul_eq_one (v783488.w505966.v511422 ch hc ce w573381 g)
    obtain ⟨C, hC, w742565⟩ := w479684 ch hc ce hβ hω g w573381
    have w167635 : ∀ u ∈ ch.Ω, ch.pt (ch.cd (v089970 γ (ch.pt u))) = v089970 γ (ch.pt u) := fun u hu =>
      (ch.bij.2 _ (v783488.w851393.w893910 g (ch.bij.1 u hu).1)).2.1
    beta_reduce
    rw [w841431 _ m1, w841431 _ hy', (ch.bij.1 v w573381).2, ← w281648]
    rw [w274246 (x := fun r => X r v) (x' := fun r => X r (ch.cd (v089970 γ (ch.pt v))))
      (t := fun r => if r = i then D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v) ^ (w * k) else D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v) ^ w)
      (l := fun r => fderiv ℂ (G r) v) (l' := fun r => fderiv ℂ (G r) (ch.cd (v089970 γ (ch.pt v)))) (ω := ω) (C := C)
      (μ := ((w : ℂ) / D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v)) • fderiv ℂ (fun v => D.w825404 (w174642.B.w656176 ℂ γ) (ch.pt v)) v)
      (A := fderiv ℂ (fun v => ch.cd (v089970 γ (ch.pt v))) v) ?_ ?_ hC, w742565, Fin.prod_univ_succAbove _ i]
    · simp only [if_pos, Fin.succAbove_ne, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro r
      by_cases h : r = i
      · subst h; simp only [X, G, if_pos, w167635 v w573381, hf.2 γ hγ _ hy', ← w281648]; ring
      · simp only [X, G, if_neg h, w167635 v w573381, (hs r).2 γ hγ _ hy', ← w281648]
    · intro r u
      by_cases h : r = i
      · subst h
        have e := w756648 ch g w573381 (w118007 r) (w * k) (fun u hu => by
          rw [w498175]; simp only [w167635 u hu, hf.2 γ hγ _ (ch.bij.1 u hu).1, ← w281648]) u
        simp only [if_pos]
        rw [e, w249303 w632629, w498175]
        simp only [X, if_pos, w498175, _root_.smul_apply, smul_eq_mul, Nat.cast_mul]
        field_simp
        try ring
      · have e := w756648 ch g w573381 (w118007 r) w (fun u hu => by
          rw [w793207 r h]; simp only [w167635 u hu, (hs r).2 γ hγ _ (ch.bij.1 u hu).1, ← w281648]) u
        simp only [if_neg h]
        rw [e, w249303 w632629]
        simp only [X, if_neg h, _root_.smul_apply, smul_eq_mul]
        field_simp
        try ring

end w860696

theorem w386490 (hc : Lie.w725101) (ce : Lie.w264051) (w088230 : w228282.w468798.w005369) (fr : Lie.w846000) : w630782 := by
  intro D β hβ
  obtain ⟨ch⟩ := v783488.w690583.ex hc ce w088230 D
  exact ⟨fun a f g κ hf hg => w884167 ch hc ce w088230 hβ a f g κ hf hg,
    fun Γ hΓ w k s f i hs hf => w513332 ch hc ce fr w088230 hβ Γ hΓ w k s f i hs hf⟩

theorem w759063 : w630782 := w386490 w581521.L.w764984 w581521.L.w926741 w228282.w468798.Q.w088230 w581521.L.w409144

end w581521.w873567
