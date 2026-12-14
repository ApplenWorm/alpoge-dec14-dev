module
public import P.M72827
public import P.M12407
public import P.M83496
public import P.M63911

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

variable {g : ℕ}



private def w976289 {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma w187563 (m : ℤ) (u : Fin g → ℤ) :
    w905737 (m • u) = (m : ℂ) • w905737 u := by
  ext j; simp [w905737]

private lemma w324327 (u v : Fin g → ℤ) :
    w905737 u ⬝ᵥ w905737 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [w905737, dotProduct]

private lemma w025869 {M : ℕ} (a : Fin g → Fin M) :
    w927379 M a = (M : ℂ)⁻¹ • w905737 (w976289 a) := by
  ext j; simp [w927379, w905737, w976289, div_eq_inv_mul]

private lemma w649710 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def w322126 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (c : w935068 g M) (w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (fun x => w304546 M τ x c) w (Pi.single k 1)

private def w526442 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (b c : w935068 g M) (w : Fin g → ℂ) : ℂ :=
  w304546 M τ w b * w322126 M τ k c w - w304546 M τ w c * w322126 M τ k b w

private lemma w181045 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    w304546 M τ (w + w905737 ((M : ℤ) • q)) c = w304546 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [w824486, w824486, w358535]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  rw [← Complex.exp_int_mul_two_pi_mul_I (w976289 c.1 ⬝ᵥ q)]
  congr 1
  rw [w025869, w187563, smul_dotProduct, dotProduct_smul, w324327]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma w204715 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (c : w935068 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    w304546 M τ (w + τ *ᵥ w905737 ((M : ℤ) • p)) c =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (w905737 p ⬝ᵥ τ *ᵥ w905737 p)) +
        ((-(2 * Real.pi * I * M)) • w905737 p) ⬝ᵥ w) * w304546 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [w824486, w824486,
    w522241 hτ]
  congr 1
  rw [← w649710 _ (p ⬝ᵥ w976289 c.2)]
  congr 1
  rw [w025869, w187563]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, smul_eq_mul,
    Int.cast_natCast, w324327]
  field_simp
  ring

private lemma w651832 {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (v μ : Fin g → ℂ) (κ : ℂ) (h : ∀ w, F (w + v) = exp (κ + μ ⬝ᵥ w) * F w) (w e : Fin g → ℂ) :
    fderiv ℂ F (w + v) e = exp (κ + μ ⬝ᵥ w) * (fderiv ℂ F w e + (μ ⬝ᵥ e) * F w) := by
  have w990265 : (fun x => F (x + v)) = fun x => exp (κ + μ ⬝ᵥ x) * F x := funext h
  have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := w) v
  rw [w990265] at h1
  rw [← h1]
  set L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, μ j • ContinuousLinearMap.proj j with w842274
  have hL : ∀ x, L x = μ ⬝ᵥ x := fun x => by
    simp [w842274, dotProduct]
  have w745081 : HasFDerivAt (fun x => κ + μ ⬝ᵥ x) L w := by
    have w387987 : (fun x => κ + μ ⬝ᵥ x) = fun x => κ + L x := funext fun x => by rw [hL]
    rw [w387987]
    exact (L.hasFDerivAt).const_add κ
  have hd := w745081.cexp.mul (hF w).hasFDerivAt
  rw [show (fun x => exp (κ + μ ⬝ᵥ x) * F x) = (fun x => exp (κ + μ ⬝ᵥ x)) * F from rfl, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hL]
  ring

private lemma w273407 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (c : w935068 g M) : Differentiable ℂ fun w => w304546 M τ w c :=
  differentiableOn_univ.mp (w459582 g M τ hτ c).differentiableOn

private lemma w433606 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (k : Fin g) (c : w935068 g M) :
    Differentiable ℂ (w322126 M τ k c) := by
  have h := differentiableOn_univ.mp ((w459582 g M τ hτ c).fderiv).differentiableOn
  exact h.clm_apply (differentiable_const _)

private lemma w406308 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g) (b c : w935068 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    w526442 M τ k b c (w + w905737 ((M : ℤ) • q)) = w526442 M τ k b c w := by
  have w998640 : ∀ d : w935068 g M,
      w322126 M τ k d (w + w905737 ((M : ℤ) • q)) = w322126 M τ k d w := by
    intro d
    unfold w322126
    rw [← fderiv_comp_add_right]
    simp only [w181045]
  unfold w526442
  rw [w998640, w998640, w181045, w181045]

private lemma w356691 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (k : Fin g) (b c : w935068 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    w526442 M τ k b c (w + τ *ᵥ w905737 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (w905737 p ⬝ᵥ τ *ᵥ w905737 p)) +
        ((-(2 * Real.pi * I * M)) • w905737 p) ⬝ᵥ w) ^ 2 * w526442 M τ k b c w := by
  have w998640 : ∀ d : w935068 g M, w322126 M τ k d (w + τ *ᵥ w905737 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (w905737 p ⬝ᵥ τ *ᵥ w905737 p)) +
        ((-(2 * Real.pi * I * M)) • w905737 p) ⬝ᵥ w) * (w322126 M τ k d w +
          (((-(2 * Real.pi * I * M)) • w905737 p) ⬝ᵥ Pi.single k 1) * w304546 M τ w d) :=
    fun d => w651832 (w273407 hτ d) _ _ _
      (fun x => w204715 hτ.1 d p x) w _
  unfold w526442
  rw [w998640, w998640, w204715 hτ.1, w204715 hτ.1]
  ring

private lemma w422836 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (k : Fin g) (b c : w935068 g M) :
    w182735 (M ^ 2 + M ^ 2) τ fun z => w526442 M τ k b c ((M : ℂ) • z) := by
  have hW : Differentiable ℂ fun w => w526442 M τ k b c w := by
    simp only [w526442]
    exact ((w273407 hτ b).mul (w433606 hτ k c)).sub
      ((w273407 hτ c).mul (w433606 hτ k b))
  have hs : Differentiable ℂ fun z : Fin g → ℂ => (M : ℂ) • z := by fun_prop
  refine ⟨hW.comp hs, fun m z => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [smul_add, show (M : ℂ) • w905737 m = w905737 ((M : ℤ) • m) by
      rw [w187563, Int.cast_natCast], w406308]
  · beta_reduce
    rw [smul_add, show (M : ℂ) • (τ *ᵥ w905737 m) = τ *ᵥ w905737 ((M : ℤ) • m) by
      rw [w187563, Int.cast_natCast, mulVec_smul], w356691 hτ, sq,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring

private lemma w410573 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (b : w935068 g M)
    {F : (Fin g → ℂ) → ℂ} (hF : F ∈ w837763 (M ^ 2) (M ^ 2) τ) :
    ∃ P : MvPolynomial (w935068 g M) ℂ, ∀ z, w304546 M τ ((M : ℂ) • z) b ≠ 0 →
      F z = w304546 M τ ((M : ℂ) • z) b ^ 2 * eval (fun a =>
        w304546 M τ ((M : ℂ) • z) a / w304546 M τ ((M : ℂ) • z) b) P := by
  have w745081 : ∀ f ∈ Submodule.span ℂ
      (Set.range fun c : w935068 g M => fun z => w304546 M τ ((M : ℂ) • z) c),
      ∃ P : MvPolynomial (w935068 g M) ℂ, ∀ z, w304546 M τ ((M : ℂ) • z) b ≠ 0 →
        f z = w304546 M τ ((M : ℂ) • z) b * eval (fun a =>
          w304546 M τ ((M : ℂ) • z) a / w304546 M τ ((M : ℂ) • z) b) P := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨X a, fun z hz => by simp [mul_div_cancel₀ _ hz]⟩
    | zero => exact ⟨0, fun z _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
    | smul s x _ hx =>
      obtain ⟨P, hP⟩ := hx
      exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, hf, hh, rfl⟩ := hx
    obtain ⟨P, hP⟩ := w745081 f (w522263 hτ hf)
    obtain ⟨Q, hQ⟩ := w745081 h (w522263 hτ hh)
    exact ⟨P * Q, fun z hz => by simp [hP z hz, hQ z hz]; ring⟩
  | zero => exact ⟨0, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
  | smul s x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩

private lemma w515098 {c d : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c w) (hd : DifferentiableAt ℂ d w) (hw : d w ≠ 0) (e : Fin g → ℂ) :
    fderiv ℂ (fun x => c x / d x) w e =
      (d w * fderiv ℂ c w e - c w * fderiv ℂ d w e) / d w ^ 2 := by
  have hinv := (hasDerivAt_inv hw).comp_hasFDerivAt w hd.hasFDerivAt
  have key : HasFDerivAt (fun x => c x / d x)
      (c w • ((-(d w ^ 2)⁻¹) • fderiv ℂ d w) + (d w)⁻¹ • fderiv ℂ c w) w := by
    refine (hc.hasFDerivAt.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  rw [key.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem w254181 : w631651 := by
  intro g
  obtain ⟨N₀, hN₀⟩ := w277337 g
  refine ⟨max N₀ 1, by omega, fun M hM hdvd τ hτ b c k => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  have w406952 : (M : ℂ) ≠ 0 := NeZero.ne _
  have hle : N₀ ≤ M ^ 2 := by
    have h1 := Nat.le_of_dvd hM hdvd
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
    omega
  obtain ⟨P, hP⟩ := w410573 hτ b
    (hN₀ (M ^ 2) (M ^ 2) hle hle τ hτ _ (w422836 hτ k b c))
  refine ⟨P, fun w hw => ?_⟩
  have hw' : (M : ℂ) • ((M : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ w406952, one_smul]
  have h := hP ((M : ℂ)⁻¹ • w) (by rwa [hw'])
  simp only [hw'] at h
  rw [w515098 ((w273407 hτ c) w)
    ((w273407 hτ b) w) hw]
  have hW : w304546 M τ w b * fderiv ℂ (fun x => w304546 M τ x c) w (Pi.single k 1) -
      w304546 M τ w c * fderiv ℂ (fun x => w304546 M τ x b) w (Pi.single k 1) =
        w526442 M τ k b c w := rfl
  rw [hW, h]
  field_simp

end w439130.w611278
