module
public import P.M90671

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module w121505

section Data

variable {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

def Cone.w346830 (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (s * t a)) fun j => algebraMap L L' s ^ 𝒞.wt j * y j

def w457685 {K : Type} [Field K] {m : ℕ} (θ : K) (n : ℤ) (N : Fin m → ℤ) (α : K) : Prop :=
  α = ∑ k, ((N k : K) / n) * θ ^ (k : ℕ)

def w091359 (m : ℕ) (n : ℤ) (N : Fin m → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C ((N k : ℚ) / n) * Polynomial.X ^ (k : ℕ)

variable (𝒞 L L') in
structure w950109 where
  w554041 : L'
  w456816 : L
  s : L
  G : L'
  A : 𝒞.Φ → L'

namespace w950109

variable (D : w950109 𝒞 L L')

def v779970 (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' := 𝒞.w346830 D.s t y

def omega (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) : L' := aeval (D.v779970 t y) (𝒞.W f) / D.G

def v806643 (g : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  IntermediateField.adjoin ℚ {D.w554041} = ⊤ ∧ IntermediateField.adjoin ℚ {D.w456816} = ⊤ ∧ D.s ≠ 0 ∧
    D.G ≠ 0 ∧ ∑ f, D.A f * aeval (D.v779970 t y) (𝒞.W f) ^ g = D.G ^ g

def w439252 (C : ℝ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ φ : L' →+* ℂ, ‖φ D.w554041‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L' →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.w554041 - ψ D.w554041‖) ∧
  (∀ φ : L →+* ℂ, ‖φ D.w456816‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.w456816 - ψ D.w456816‖) ∧
  (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-C) ≤ ‖φ (D.v779970 t y (Sum.inl a))‖) ∧
    ∀ v, ‖φ (D.v779970 t y v)‖ ≤ Real.exp C) ∧
  (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-C) ≤ ‖φ (D.omega t y f)‖) ∧
    ∀ f, ‖φ (D.omega t y f)‖ ≤ Real.exp C) ∧
  ∀ (φ : L' →+* ℂ) f, ‖φ (D.A f)‖ ≤ Real.exp C

def w371564 (q : ℕ) (α : L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → w.valuation L' α ≤ 1

def w391889 {ι : Type} (q : ℕ) (v : ι → L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
    (∀ i, w.valuation L' (v i) ≤ 1) ∧ ∃ i, w.valuation L' (v i) = 1

def w985714 (S : Finset ℕ) (c₀ : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∃ θ : 𝓞 L, D.w456816 = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  (∃ θ : 𝓞 L', D.w554041 = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  ∀ q ∈ S, w391889 q (fun a => D.v779970 t y (Sum.inl a)) ∧
    (∀ j, w371564 q (D.v779970 t y (Sum.inr j))) ∧ (∀ f, w371564 q (D.A f)) ∧
    w391889 q (D.omega t y)

def w392824 (S : Finset ℕ) (n : ℤ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) ∧
  ∀ q : ℕ, q.Prime → q ∉ S →
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816)))) = 1 ∧
      w.valuation L' D.G = 1) ∧
    w391889 q (fun a => D.v779970 t y (Sum.inl a)) ∧
    (∀ j, w371564 q (D.v779970 t y (Sum.inr j))) ∧
    w391889 q (fun f => aeval (D.v779970 t y) (𝒞.W f))

variable (d₀ d' : ℕ)

def w012522 (c : Bool) (t : 𝒞.θ → L) (y : 𝒞.η → L') (ζ : w121505 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (den c) ∧
  minpoly ℚ D.w554041 = w091359 d' (ζ (den c)) (fun k => ζ (w572915 c k)) ∧
  minpoly ℚ D.w456816 = w091359 d₀ (ζ (den c)) (fun k => ζ (w754674 c k)) ∧
  w457685 D.w554041 (ζ (den c)) (fun k => ζ (w155841 c k)) (algebraMap L L' D.w456816) ∧
  (∀ a, w457685 D.w456816 (ζ (den c)) (fun k => ζ (w581720 c a k)) (D.s * t a)) ∧
  (∀ j, w457685 D.w554041 (ζ (den c)) (fun k => ζ (w744859 c j k)) (D.v779970 t y (Sum.inr j))) ∧
  w457685 D.w554041 (ζ (den c)) (fun k => ζ (w727109 c k)) D.G ∧
  ∀ f, w457685 D.w554041 (ζ (den c)) (fun k => ζ (w723223 c f k)) (D.A f)

end w950109

variable (d₀ d' : ℕ)

def w112390 (D w557457 : w950109 𝒞 L L') (ζ : w121505 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ w197796 ∧ w457685 D.w554041 (ζ w197796) (fun k => ζ (w023420 k)) w557457.w554041 ∧
    w457685 w557457.w554041 (ζ w197796) (fun k => ζ (w650091 k)) D.w554041 ∧
    w457685 D.w456816 (ζ w197796) (fun k => ζ (w753380 k)) (w557457.s / D.s)

def w950109.w354676 (D : w950109 𝒞 L L') (g a : ℕ) : ℚ :=
  Algebra.norm ℚ (algebraMap L L' (Polynomial.aeval D.w456816 (Polynomial.derivative (minpoly ℚ D.w456816))) * D.G) ^
    (g * a)

def w467481 (D w557457 : w950109 𝒞 L L') (n w253057 : ℤ) (g e a a' : ℕ) : ℚ :=
  (n : ℚ) ^ a' * D.w354676 g a *
      Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) ^ (-(w546809 (𝒞 := 𝒞) g e a)).toNat /
    ((w253057 : ℚ) ^ a' * w557457.w354676 g a *
      Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) ^ (w546809 (𝒞 := 𝒞) g e a).toNat)

def w642414 (S : Finset ℕ) (A : ℤ) : ℕ := ∏ q ∈ S, q ^ padicValInt q A

def w209210 (X : ℚ) (S : Finset ℕ) (ζ : w121505 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (v485645 1) ∧ IsCoprime (ζ (v485645 0)) (ζ (v485645 1)) ∧
    ((ζ (v485645 0) : ℚ) / ζ (v485645 1)) = X ∧ ζ (v485645 2) = w642414 S (ζ (v485645 0)) ∧
    ζ (v485645 0) = ζ (v485645 2) * ζ (v485645 3) ∧
    ζ (v485645 4) * ζ (v485645 1) + ζ (v485645 5) * ζ (v485645 2) = 1 ∧
    0 ≤ ζ (v485645 4) ∧ ζ (v485645 4) < ζ (v485645 2)

end Data

open w950109

def w256841 {L ι : Type} [Field L] [NumberField L] [Finite ι] (t : ι → L) : ℝ :=
  logHeight t / finrank ℚ L

def Cone.w846342 (𝒞 : Cone) (d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) {L L' : Type} [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Prop :=
  finrank ℚ L' ≤ d ∧ IntermediateField.adjoin L (Set.range y) = ⊤ ∧
    (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) ∧ aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0 ∧
    t a₀ ≠ 0 ∧ (∃ f, aeval (𝒞.w071940 t y) (𝒞.W f) ≠ 0) ∧
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (w256841 t + 1)

def w897600 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.w846342 d K a₀ α t y →
      ∃ D : w950109 𝒞 L L', D.v806643 g t y ∧ D.w439252 C t y ∧
        logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ C * (w256841 t + 1) ∧
        logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C * (w256841 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C * (w256841 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C * (w256841 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C * (w256841 t + 1)

def w953641 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : w950109 𝒞 L L'), 𝒞.w846342 d K a₀ α t y →
      D.v806643 g t y → D.w439252 C₀ t y →
      logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      ∃ ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.w012522 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ C * (w256841 t + 1) ∧
        ∀ l, v232321 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp C

def w580551 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : w950109 𝒞 L L') (n : ℤ), 𝒞.w846342 d K a₀ α t y →
      D.v806643 g t y → D.w439252 C₀ t y →
      logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      0 < n → Real.log n ≤ C₀ * (w256841 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.w392824 S n t y ∧
        ∑ q ∈ S, Real.log q ≤ C * (w256841 t + 1)

def w713814 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : w950109 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.w846342 d K a₀ α t y → D.v806643 g t y → D.w439252 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.w392824 S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (w256841 t + 1) →
      ∃ w557457 : w950109 𝒞 L L', w557457.v806643 g t y ∧ w557457.w985714 S c₀ t y ∧
        logHeight ![(1 : L'), w557457.w554041] / finrank ℚ L' ≤ C * (w256841 t + 1) ∧
        logHeight ![(1 : L), w557457.w456816] / finrank ℚ L ≤ C * (w256841 t + 1) ∧
        logHeight ![(1 : L), w557457.s / D.s] / finrank ℚ L ≤ C * (w256841 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), w557457.v779970 t y v] / finrank ℚ L' ≤ C * (w256841 t + 1)) ∧
        logHeight ![(1 : L'), w557457.G] / finrank ℚ L' ≤ C * (w256841 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), w557457.A f] / finrank ℚ L' ≤ C * (w256841 t + 1)

def w078167 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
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
        Real.log (ζ (den false)) ≤ C * (w256841 t + 1) ∧
        ∀ l, v232321 false l → w439130.v023688 (ζ l) ≤ C * (w256841 t + 1)

def w592046 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D w557457 : w950109 𝒞 L L'), 𝒞.w846342 d K a₀ α t y →
      D.v806643 g t y → w557457.v806643 g t y →
      logHeight ![(1 : L'), D.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L'), w557457.w554041] / finrank ℚ L' ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      logHeight ![(1 : L), w557457.s / D.s] / finrank ℚ L ≤ C₀ * (w256841 t + 1) →
      ∃ ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, w112390 _ _ D w557457 ζ ∧
        ∀ l : w697648 (finrank ℚ L) (finrank ℚ L'), w439130.v023688 (ζ (Sum.inr (Sum.inl l))) ≤
          C * (w256841 t + 1)

def w025743 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (X : ℚ) (S : Finset ℕ), X ≠ 0 → (∀ q ∈ S, q.Prime) →
    ∃ ζ : Fin 6 → ℤ, ∀ ζ' : w121505 𝒞 d₀ d' → ℤ, (∀ i, ζ' (v485645 i) = ζ i) →
      w209210 _ _ X S ζ' ∧ ∀ i, w439130.v023688 (ζ i) ≤ 2 * logHeight₁ X + 1

def w468632 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D w557457 : w950109 𝒞 L L') (n w253057 : ℤ) (S : Finset ℕ),
      𝒞.w846342 d K a₀ α t y → D.v806643 g t y → D.w439252 C₀ t y →
      (∀ q ∈ S, q.Prime) → D.w392824 S n t y → 0 < n →
      w557457.v806643 g t y → w557457.w985714 S c₀ t y → 0 < w253057 →
      (∀ q ∈ S, padicValInt q w253057 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L') - e * w256841 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * w256841 t -
          C * (a + a' + 1) ≤
        Real.log (w642414 S (w467481 D w557457 n w253057 g e a a').num)

def w048188 : Prop :=
  ∀ (𝒞 : Cone) (g e d a a' : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) (L L' : Type) [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (D w557457 : w950109 𝒞 L L') (S : Finset ℕ) (ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ),
    𝒞.w846342 d K a₀ α t y → D.v806643 g t y → w557457.v806643 g t y →
    D.w012522 _ _ true t y ζ → w557457.w012522 _ _ false t y ζ → w112390 _ _ D w557457 ζ →
    w209210 _ _ (w467481 D w557457 (ζ (den true)) (ζ (den false)) g e a a') S ζ →
    (∀ i, eval ζ (w198722 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') g e a a' i) = 0) ∧
      eval ζ (w641284 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ≠ 0

def w326632 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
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
        logHeight₁ (w467481 D w557457 n w253057 g e a a') ≤ C * (a + a' + 1) * (w256841 t + 1)

def w357160 : Prop :=
  w486229 → w897600 → w953641 → w580551 →
    w713814 → w078167 → w592046 → w025743 → w326632 → w468632 →
    w048188 → w270050

def w100674 : Prop :=
  w127710 → w058280 → w584420 → w068067 →
    w561587 → w897600

def w798433 : Prop := w469476 → w402889 → w953641

def w820500 : Prop :=
  w668779 → w744224 → w803854 → w068067 →
    w561587 → w713814

def w381442 : Prop := w469476 → w402889 → w078167

def w603720 : Prop := w402889 → w592046


def w309193 : Prop := w402889 → w580551

def w948753 : Prop := w402889 → w326632

end w439130.w611278
