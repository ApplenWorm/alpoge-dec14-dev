module
public import P.M13323

public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Filter Topology

private theorem w681651 {g M : ℕ} (P : MvPolynomial (w935068 g M) ℂ) :
    P ∈ w341971 g M ↔
      ∀ (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → eval (s • w667951 M τ) P = 0 := by
  have key : ∀ σ : ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ},
      w090014 g M P σ = eval (σ.1 • w667951 M σ.2.1) P := by
    intro σ
    induction P using MvPolynomial.induction_on with
    | C a => simp [w090014]
    | add p q hp hq => simp [hp, hq]
    | mul_X p c hp =>
      rw [map_mul, Pi.mul_apply, hp]
      simp [w090014]
  rw [w341971, RingHom.mem_ker]
  constructor
  · intro h s τ hτ
    rw [← key ⟨s, ⟨τ, hτ⟩⟩]
    exact congrFun h ⟨s, ⟨τ, hτ⟩⟩
  · intro h
    funext σ
    rw [key]
    exact h σ.1 σ.2.1 σ.2.2

private theorem w869520 (g : ℕ) :
    w137641 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [one_apply, hij]
  rw [h]
  exact PosDef.one

private def w023032 {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (x : Fin g → ℝ) : ℝ :=
  x ⬝ᵥ (τ.map Complex.im *ᵥ x) + t.re * (x ⬝ᵥ (Δ.map Complex.im *ᵥ x)) +
    t.im * (x ⬝ᵥ (Δ.map Complex.re *ᵥ x))

private def w314032 {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) : Set ℂ :=
  {t | ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < w023032 τ Δ t x}

variable {g : ℕ}

private theorem w001819 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (τ + t • Δ).map Complex.im =
      τ.map Complex.im + t.re • Δ.map Complex.im + t.im • Δ.map Complex.re := by
  ext i j
  simp [Complex.mul_im]
  ring

private theorem w310864 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (x : Fin g → ℝ) :
    x ⬝ᵥ ((τ + t • Δ).map Complex.im *ᵥ x) = w023032 τ Δ t x := by
  rw [w001819]
  simp [w023032, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

private theorem w919598 (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (c : ℝ)
    (x : Fin g → ℝ) : w023032 τ Δ t (c • x) = c ^ 2 * w023032 τ Δ t x := by
  simp only [w023032, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem w907835 {τ Δ : Matrix (Fin g) (Fin g) ℂ} {t : ℂ}
    (h : w137641 (τ + t • Δ)) : t ∈ w314032 τ Δ := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [← w310864]
  simpa using h.2.dotProduct_mulVec_pos hx0

private theorem w760468 {τ Δ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hΔ : Δ.IsSymm) {t : ℂ} (ht : t ∈ w314032 τ Δ) : w137641 (τ + t • Δ) := by
  have hs : (τ + t • Δ).IsSymm := hτ.add (hΔ.smul t)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · change ((τ + t • Δ).map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hs.eq]
  · rw [star_trivial, w310864]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn]
    have hpos := ht _ hy
    have e : w023032 τ Δ t x = ‖x‖ ^ 2 * w023032 τ Δ t (‖x‖⁻¹ • x) := by
      rw [w919598, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
    rw [e]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hx) 2) hpos

private theorem w680213 (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    IsOpen (w314032 τ Δ) := by
  have hq : ∀ A : Matrix (Fin g) (Fin g) ℝ,
      Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A *ᵥ p.2) := fun A =>
    continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  have hc : Continuous fun p : ℂ × (Fin g → ℝ) => w023032 τ Δ p.1 p.2 :=
    ((hq _).add ((Complex.continuous_re.comp continuous_fst).mul (hq _))).add
      ((Complex.continuous_im.comp continuous_fst).mul (hq _))
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun s x => 0 < w023032 τ Δ s x) fun x hx =>
      (isOpen_lt continuous_const hc).mem_nhds (ht x hx)

private theorem w980837 (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ (w314032 τ Δ) := by
  intro s hs t ht a b ha hb hab x hx
  have e : w023032 τ Δ (a • s + b • t) x = a * w023032 τ Δ s x + b * w023032 τ Δ t x := by
    simp only [w023032, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    linear_combination (-(x ⬝ᵥ (τ.map Complex.im *ᵥ x))) * hab
  rw [e]
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ht x hx
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hs x hx)) (mul_nonneg hb (ht x hx).le)

private theorem w983984 (hθ : w825732) {M : ℕ}
    (a b : ℂ) (τ Δ : Matrix (Fin g) (Fin g) ℂ) (hΔ : Δ.IsSymm)
    (P : MvPolynomial (w935068 g M) ℂ) :
    DifferentiableOn ℂ (fun t : ℂ => eval ((a + t * b) • w667951 M (τ + t • Δ)) P)
      {t | w137641 (τ + t • Δ)} := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiableOn_const a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p c hp =>
    simp only [eval_mul, eval_X, Pi.smul_apply, smul_eq_mul]
    exact hp.mul (((differentiableOn_const a).add (differentiableOn_id.mul
      (differentiableOn_const b))).mul (hθ g M c τ Δ hΔ))

theorem w856935 : w132348 := by
  intro hθ g M
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (w935068 g M) ℂ) ∈ w341971 g M := htop ▸ Submodule.mem_top
    have := (w681651 1).1 h1 1 _ (w869520 g)
    simp at this
  · by_contra w713276
    obtain ⟨hP, hQ⟩ := not_or.1 w713276
    simp only [w681651, not_forall] at hP hQ
    obtain ⟨s₁, τ₁, hτ₁, hP₁⟩ := hP
    obtain ⟨s₂, τ₂, hτ₂, hQ₂⟩ := hQ
    have hΔ : (τ₂ - τ₁).IsSymm := hτ₂.1.sub hτ₁.1
    have hUS : w314032 τ₁ (τ₂ - τ₁) ⊆ {t | w137641 (τ₁ + t • (τ₂ - τ₁))} :=
      fun t ht => w760468 hτ₁.1 hΔ ht
    have h0 : (0 : ℂ) ∈ w314032 τ₁ (τ₂ - τ₁) := w907835 (by simpa using hτ₁)
    have h1 : (1 : ℂ) ∈ w314032 τ₁ (τ₂ - τ₁) := w907835 (by simpa using hτ₂)
    have hUo := w680213 τ₁ (τ₂ - τ₁)
    have hf := (w983984 hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ P).mono hUS
    have hh := (w983984 hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ Q).mono hUS
    have w029106 : eval ((s₁ + (0 : ℂ) * (s₂ - s₁)) • w667951 M (τ₁ + (0 : ℂ) • (τ₂ - τ₁))) P
        ≠ 0 := by simpa using hP₁
    have w000881 : (fun t : ℂ => eval ((s₁ + t * (s₂ - s₁)) •
        w667951 M (τ₁ + t • (τ₂ - τ₁))) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [(hf.continuousOn.continuousAt (hUo.mem_nhds h0)).eventually_ne w029106,
        hUo.mem_nhds h0] with t hft htU
      have hz := (w681651 (P * Q)).1 hPQ (s₁ + t * (s₂ - s₁)) _ (hUS htU)
      rw [eval_mul] at hz
      exact (mul_eq_zero.1 hz).resolve_left hft
    have w579418 := (hh.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (w980837 τ₁ (τ₂ - τ₁)).isPreconnected h0 w000881 h1
    exact hQ₂ (by simpa using w579418)

end w439130.w611278
