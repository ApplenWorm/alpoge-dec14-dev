module
public import P.M03602
public import P.M87805
public import P.M71067

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial NumberField Height Module w121505

section w487015

variable {𝒞 : Cone} {d₀ d' : ℕ}

variable (𝒞 d') in
abbrev w115266 (w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  Fin d' ⊕ ({G // G ∈ w083519} × Fin d') ⊕ Fin d'

variable (𝒞 d') in
abbrev w999851 (w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  (Bool × w115266 𝒞 d' w083519) ⊕ w156223 𝒞 d' ⊕ Fin 3

def w067669 (w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g : ℕ) (c : Bool) :
    w115266 𝒞 d' w083519 → w433030 𝒞 d₀ d'
  | Sum.inl k => w208096 c ((w335294 c).comp (w114471 c)) k
  | Sum.inr (Sum.inl (G, k)) => w208096 c (aeval (w650741 c) G.1) k
  | Sum.inr (Sum.inr k) => w208096 c
      (∑ f, w252135 c f * aeval (w650741 c) (𝒞.W f) ^ g - w132028 c ^ g) k

def w215657 (w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g e a a' : ℕ) :
    w999851 𝒞 d' w083519 → w433030 𝒞 d₀ d'
  | Sum.inl (c, i) => w146543 (w067669 w083519 g c i)
  | Sum.inr (Sum.inl i) => w146543 (w897279 i)
  | Sum.inr (Sum.inr i) => w332275 g e a a' i

end w487015

def w922907 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    Ideal.span (w083519 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I →
    (∀ ζ : w121505 𝒞 d₀ d' → ℤ, ζ (den true) ≠ 0 → ζ (den false) ≠ 0 → ζ w197796 ≠ 0 →
      ((∀ i, eval ζ (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, eval ζ (w215657 (d₀ := d₀) (d' := d') w083519 g e a a' i) = 0)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (w080701.w702044 p) S]
      (x : w300491 p (w121505 𝒞 d₀ d') S),
      IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      ((∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, aeval x (w215657 (d₀ := d₀) (d' := d') w083519 g e a a' i) = 0)

def w134858 (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    w083519.card ≤ N → (∀ G ∈ w083519, G.totalDegree ≤ N ∧ ∀ m, |G.coeff m| ≤ N) →
    Fintype.card 𝒞.θ ≤ N → Fintype.card 𝒞.η ≤ N → Fintype.card 𝒞.Φ ≤ N → 𝒞.k₁ ≤ N →
    (∀ y, 𝒞.wt y ≤ N) → (∀ f, (𝒞.W f).totalDegree ≤ N ∧ ∀ m, |(𝒞.W f).coeff m| ≤ N) →
    (𝒞.Δ α).totalDegree ≤ N → (∀ m, |(𝒞.Δ α).coeff m| ≤ N) →
    d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N →
    w299498 (w215657 (d₀ := d₀) (d' := d') w083519 g e a a') (F N a a') ∧
      (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).totalDegree ≤ F N a a' ∧
      ∀ m, |(w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).coeff m| ≤ F N a a'

def w025147 : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2) ∧
    w134858 F

def w710036 (a' p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N → b ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p₀ N a < p → a * b ≤ p →
    ∀ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth, 𝒞.w103428 p g e b P →
      ∀ c : Bool, ∃ R, w972122 (d₀ := d₀) (d' := d') p g a b (a' N a) a₀ c P R

def w663747 : Prop :=
  ∃ a' p₀ : ℕ → ℕ → ℕ, Computable₂ a' ∧ Computable₂ p₀ ∧ w710036 a' p₀

def w760198 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth), 𝒞.w103428 p g e b P →
    ∀ R R' : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'),
      w972122 p g a b a' a₀ true P R → w972122 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S),
        (∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 1)) * R) =
          ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 0)) * R')

def w097960 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth), 𝒞.w103428 p g e b P →
    ∀ R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'), w972122 p g a b a' a₀ true P R →
    ∀ (x : w300491 p (w121505 𝒞 d₀ d') (w080701.w702044 p)) (ρ : Fin d' → WittVector p (w080701.w702044 p)),
      (∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (w026991 true).map (w335304 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (w080701.w702044 p) _ (w322904 true x (ρ σ)) (P f) ≠ 0) →
      ev (w080701.w702044 p) _ x R ≠ 0

def w891959 (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d n : ℕ), 𝒞.w016848 N → 0 < g → g ≤ N → e ≤ N → d ≤ N →
    ∀ a : ℕ, a₁ n ≤ a → ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A),
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) → aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + 1 / (n + 1 : ℝ)) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) +
          C N n a a' < g * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / d') →
      ∃ ζ : w121505 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (v485645 2) ∧
        (∀ l, w439130.v023688 (ζ l) ≤ C N n a a' * (logHeight t / d₀ + 1)) ∧
        (∀ l, v232321 true l → w439130.v023688 (ζ l) ≤ w439130.v023688 (ζ (den true)) + C N n a a') ∧
        a' * w439130.v023688 (ζ (den true)) + a * (logHeight t / d₀) / (2 * (n + 1)) ≤
          Real.log ((ζ (v485645 2) : ℤ) : ℝ)

def w309734 : Prop :=
  ∃ (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable a₁ ∧
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ w891959 a₁ C

section w224391

open w950109

def w532287 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → d ≤ N → K ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.w846342 d K a₀ α t y →
      ∃ D : w950109 𝒞 L L', D.v806643 g t y ∧ D.w439252 (F N) t y ∧
        logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ F N * (w256841 t + 1) ∧
        logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ F N * (w256841 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ F N * (w256841 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ F N * (w256841 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ F N * (w256841 t + 1)

def w020055 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : w950109 𝒞 L L'), 𝒞.w846342 d K a₀ α t y →
      D.v806643 g t y → D.w439252 C₀ t y →
      logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      ∃ ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.w012522 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ F N * (w256841 t + 1) ∧
        ∀ l, v232321 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp (F N)

def w899270 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : w950109 𝒞 L L') (n : ℤ), 𝒞.w846342 d K a₀ α t y →
      D.v806643 g t y → D.w439252 C₀ t y →
      logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      0 < n → Real.log n ≤ C₀ * (w256841 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.w392824 S n t y ∧
        ∑ q ∈ S, Real.log q ≤ F N * (w256841 t + 1)

def w023478 (c₀ F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N → 0 < c₀ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : w950109 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.w846342 d K a₀ α t y → D.v806643 g t y → D.w439252 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.w392824 S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (w256841 t + 1) →
      ∃ w557457 : w950109 𝒞 L L', w557457.v806643 g t y ∧ w557457.w985714 S (c₀ N) t y ∧
        logHeight ![(1 : L'), w557457.w554041] / finrank ℚ L' ≤ F N * (w256841 t + 1) ∧
        logHeight ![(1 : L), w557457.w456816] / finrank ℚ L ≤ F N * (w256841 t + 1) ∧
        logHeight ![(1 : L), w557457.s / D.s] / finrank ℚ L ≤ F N * (w256841 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), w557457.v779970 t y v] / finrank ℚ L' ≤ F N * (w256841 t + 1)) ∧
        logHeight ![(1 : L'), w557457.G] / finrank ℚ L' ≤ F N * (w256841 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), w557457.A f] / finrank ℚ L' ≤ F N * (w256841 t + 1)

def w432467 (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → d ≤ N →
    K ≤ N → C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (w557457 : w950109 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.w846342 d K a₀ α t y → w557457.v806643 g t y → w557457.w985714 S c₀ t y →
      logHeight ![(1 : L'), w557457.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), w557457.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      (∀ v, logHeight ![(1 : L'), w557457.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      logHeight ![(1 : L'), w557457.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      (∀ f, logHeight ![(1 : L'), w557457.A f] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      ∃ ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, w557457.w012522 _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ F N c₀ * (w256841 t + 1) ∧
        ∀ l, v232321 false l → w439130.v023688 (ζ l) ≤ F N c₀ * (w256841 t + 1)

def w532861 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D w557457 : w950109 𝒞 L L'), 𝒞.w846342 d K a₀ α t y →
      D.v806643 g t y → w557457.v806643 g t y →
      logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L'), w557457.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), w557457.s / D.s] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      ∃ ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, w112390 _ _ D w557457 ζ ∧
        ∀ l : w697648 (finrank ℚ L) (finrank ℚ L'), w439130.v023688 (ζ (Sum.inr (Sum.inl l))) ≤
          F N * (w256841 t + 1)

def w116969 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D w557457 : w950109 𝒞 L L') (n w253057 : ℤ),
      𝒞.w846342 d K a₀ α t y → D.v806643 g t y → w557457.v806643 g t y →
      logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), w557457.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L'), w557457.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), w557457.s / D.s] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      0 < n → 0 < w253057 → Real.log n ≤ C₀ * (w256841 t + 1) →
      Real.log w253057 ≤ C₀ * (w256841 t + 1) →
      w467481 D w557457 n w253057 g e a a' ≠ 0 ∧
        logHeight₁ (w467481 D w557457 n w253057 g e a a') ≤ F N * (a + a' + 1) * (w256841 t + 1)

def w173292 (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.w016848 N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ, 0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D w557457 : w950109 𝒞 L L') (n w253057 : ℤ) (S : Finset ℕ),
      𝒞.w846342 d K a₀ α t y → D.v806643 g t y → D.w439252 C₀ t y →
      (∀ q ∈ S, q.Prime) → D.w392824 S n t y → 0 < n →
      w557457.v806643 g t y → w557457.w985714 S c₀ t y → 0 < w253057 →
      (∀ q ∈ S, padicValInt q w253057 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L') - e * w256841 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * w256841 t -
          F N c₀ * (a + a' + 1) ≤
        Real.log (w642414 S (w467481 D w557457 n w253057 g e a a').num)

def w865774 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ w532287 F

def w253476 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ w020055 F

def w268128 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ w899270 F

def w788104 : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ w023478 c₀ F

def w845355 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ w432467 F

def w948293 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ w532861 F

def w502646 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ w116969 F

def w538890 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ w173292 F

def w156709 : Prop :=
  w234915 → w807728 → w259028 → w457900 →
    w100920 → w865774

def w102277 : Prop :=
  w561002 → w862182 → w253476

def w025252 : Prop := w862182 → w268128

def w711682 : Prop :=
  w246088 → w262410 → w253405 → w457900 →
    w100920 → w788104

def w939677 : Prop := w561002 → w862182 → w845355

def w051993 : Prop := w862182 → w948293

def w648320 : Prop := w862182 → w502646

def w420790 : Prop :=
  w177073 → w865774 → w253476 → w268128 →
    w788104 → w845355 → w948293 → w025743 → w502646 →
    w538890 → w048188 → w309734

end w224391

def w371875 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b N : ℕ) (p₀ : ℕ → ℕ), 𝒞.w016848 N → 0 < g → g ≤ N → e ≤ N → b ≤ N →
    𝒞.w276765 g e b p₀ → ∀ d n : ℕ, p₀ d ≤ N →
      𝒞.w738372 g e d (1 / (n + 1 : ℝ)) fun D _ => g * D + C N d n

def w316986 : Prop :=
  ∃ C : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) ∧
    w371875 C

def w444504 : Prop :=
  w400498 → w922907 → w025147 →
    w029791 → w663747 → w760198 → w097960 →
    w904445 → w309734 → w065085 → w177073 →
    w316986

def w421168 : Prop :=
  w524339 → w316986 → w582910 → w134122 →
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ w817843 M₀ C

end w439130.w611278
