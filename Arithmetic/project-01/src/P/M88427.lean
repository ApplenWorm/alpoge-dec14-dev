module
public import P.M39483
public import P.M99537

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open NumberField IsDedekindDomain Module AlgebraicGeometry Height

def w281536 (D : ℕ) : ℝ :=
  2 * Real.log D.factorial

def w192119 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → w384642 w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ w235342 K S + C D d

def w775996 (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : w864268 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.v566686 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.w428201 w) →
        w864268.w420814 t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : w935068 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ w137641 τ ∧ w046480 i (w667951 M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          w254151 u τ N R ∧
          ∀ w ∉ S, (((D g M d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → w384642 w L

def w148687 (M₀ : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ 8 ∣ M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : w864268 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.v566686 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.w428201 w) →
        w864268.w420814 t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : w935068 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        w137641 τ ∧ w046480 i (w667951 M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          w254151 u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + 1 / (n + 1 : ℝ)) * w235342 K S + C g n M d

def w849954 (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (w230289 : ℕ → ℕ → ℝ)
    (g n M d : ℕ) : ℝ :=
  (8 * g + 1 / (n + 1 : ℝ)) * w230289 (D g M d) d +
    ∑ k ∈ Finset.range (D g M d + 1), (C₁ (8 * g) n M k : ℝ)

def w554056 : Prop :=
  w192119 fun D _ => w281536 D

def w764036 : Prop :=
  ∀ (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (w230289 : ℕ → ℕ → ℝ),
    w316655 M₁ C₁ → w775996 D → w192119 w230289 →
      w148687 (fun g n => 8 * M₁ (8 * g) n) D (w849954 C₁ D w230289)

theorem w768819 {M₀ : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : w148687 M₀ D C) : w276027 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, w376869, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, w376869, fun M hM hdvd d => ⟨D g M d, C g n M d, ?_⟩⟩
  intro K _ X S σ U t u hK hX w926297 w354342
  obtain ⟨L, _, _, i, τ, y, N, R, hτ, hy, w114902, hfac, hb⟩ :=
    h' M hM hdvd d K X S σ U t u hK hX w926297 w354342
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, w114902, hfac, hb.trans ?_⟩
  have hw : 0 ≤ w235342 K S := by
    unfold w235342
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) ?_)
      (Nat.cast_nonneg _)
    exact w441119 K
  have : (8 * g + 1 / (n + 1 : ℝ)) ≤ 8 * g + ε := by linarith
  nlinarith

theorem w013612 {C : ℕ → ℕ → ℝ} (h : w192119 C) :
    w633139 :=
  fun D d => ⟨C D d, fun K L _ _ hKL hK hL S hS => h D d K L hKL hK hL S hS⟩

theorem w805606 {D : ℕ → ℕ → ℕ → ℕ} (h : w775996 D) :
    w179351 :=
  fun g M hM w376869 d => ⟨D g M d, fun K _ X S σ U t u hK hX w926297 w354342 =>
    h g M hM w376869 d K X S σ U t u hK hX w926297 w354342⟩

theorem w892827 (hS : w764036)
    (hR : w554056) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : w316655 M₁ C₁) (hA : w775996 D) :
    w148687 (fun g n => 8 * M₁ (8 * g) n) D
      (w849954 C₁ D fun D _ => w281536 D) :=
  hS M₁ C₁ D _ hθ hA hR

end w439130.w611278.w960567
