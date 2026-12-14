module
public import P.M04527
public import P.M01925

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

def w646495 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∀ w, m.w229363 w ≠ ⊥

def w832702 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          ∃ h : ℝ, m.w309385 = (h : EReal)

def w409825 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g),
    m.v703907 → (∀ w, m.w229363 w ≠ ⊥) →
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.w229363 w ≤ (w823236 w w c : EReal)) →
    (Function.support m.w229363).Finite → ∃ h : ℝ, m.w309385 = (h : EReal)

theorem w599275 (hB : w882261) (w522713 : w646495)
    (hH : w409825) : w832702 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hB g
  obtain ⟨M₂, hM₂, hC⟩ := w522713 g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  obtain ⟨hc, hfin⟩ := hA M hM d₁ τ hτ L i y hy hζ hD F ρ hρ m hm
  exact hH g L _ m hm (hC M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm) hc hfin

theorem w321078 (w990699 : w277865) (h₃ : w056412)
    (h₄ : w642871) (h₆ : w991173) (h₇ : w885533)
    (h₈ : ∀ g, @w991204 g) (h₉ : ∀ g, @w109744 g) (hAn : w944295)
    (w025539 : w521579) (w016013 : w313331) (w330560 : w044007)
    (w418712 : w796956) (w820612 : w695167) (w553999 : w361780)
    (w823719 : w589034) (w901567 : w428899) (w746938 : w995227)
    (w407404 : w797020) (w758730 : w280485)
    (w328260 : w352135) (w951566 : w523923)
    (w285542 : w149253) (h₁₁ : ∀ g, @w286548 g)
    (w522713 : w646495) (hH : w409825) : w832702 :=
  w599275
    (w206682
      (w058612 w990699 h₃ h₄
        (w533337 w990699 hAn w025539 w016013 w330560 w418712 w820612 w553999 w823719 w901567
          w746938 w407404 w758730 w328260 w951566) h₆ h₇ h₈ h₉)
      w285542 h₁₁)
    w522713 hH

end w439130.w611278
