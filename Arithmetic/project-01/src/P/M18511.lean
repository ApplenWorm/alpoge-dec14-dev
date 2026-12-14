module
public import P.M52630
public import P.M13652
public import P.M15766

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Module MvPolynomial MeasureTheory

variable {g M : ℕ}

def w187704 {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E']
    (φ : E →+* E') (Γ : E' ≃+* E') : Prop :=
  (∀ x, Γ (φ x) = φ x) ∧ ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')

def w360040 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) : Prop :=
  w137641 τ ∧ (∀ c, ‖ε c‖ = 1) ∧ RingHom.ker ρ = w669031 L s τ M σ ε ∧
    (∀ P ∈ RingHom.ker ρ, aeval (fun c => w944897 hM ρ c) P = 0) ∧
    w297811 ρ s τ σ ε ∧ w483532 hM ρ s τ σ ε

def w737906 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ γ : L ≃ₐ[K] L, ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)

def w676659 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', (∀ Γ : E' ≃+* E', w187704 (L := L) φ Γ → Γ e = e) →
      e ∈ Set.range φ

def w679311 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', e ≠ 0 →
      (∀ Γ : E' ≃+* E', w187704 (L := L) φ Γ → ∃ c : L,
        Γ e = algebraMap L E' c * e) →
      ∃ l : L, l ≠ 0 ∧ algebraMap L E' l * e ∈ Set.range φ

def w820237 : Prop :=
  w737906 → w676659 → w679311

def w536922 : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ m : w219925 L E' g, ∃ n : w219925 L E' g,
      (∀ j, (n.coord j : E') = Γ (m.coord j)) ∧ (n.coeff : E') = Γ m.coeff ∧
      ∀ s : L →+* ℂ, n.w484065 s = m.w484065 (s.comp (γ : L →+* L))

def w308975 : Prop :=
  ∀ (g : ℕ) (L E : Type) [Field L] [CharZero L] [Field E] [Algebra L E] (m m' : w219925 L E g),
    m.v489398 ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ m.v489398 = e • m'.v489398

def w112911 : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ (m m' n n' : w219925 L E' g) (e : E'),
      (∀ j, (n.coord j : E') = Γ (m.coord j)) → (n.coeff : E') = Γ m.coeff →
      (∀ j, (n'.coord j : E') = Γ (m'.coord j)) → (n'.coeff : E') = Γ m'.coeff →
      m.v489398 = e • m'.v489398 → n.v489398 = Γ e • n'.v489398

def w686035 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : w219925 L K g) (c : L)
    (hc : c ≠ 0), (m.smul c hc).v489398 = algebraMap L K c • m.v489398

def w049351 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    Nonempty (w219925 L E' g) → Nonempty (w219925 K E g)

def w080034 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ m m' : w219925 L E' g, m.v703907 → m'.v703907 →
      ∃ a : L, a ≠ 0 ∧ m.v489398 = algebraMap L E' a • m'.v489398) →
    (∀ (m m' : w219925 L E' g) (a : L), a ≠ 0 → m.v489398 = algebraMap L E' a • m'.v489398 →
      m'.v703907 → m.v703907) →
    (∃ m₁ : w219925 L E' g, m₁.v703907) → Nonempty (w219925 K E g) →
    ∃ m : w219925 K E g, m.v703907 ∧ ∃ m' : w219925 L E' g, m'.v703907 ∧
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L))

def w774688 : Prop :=
  w008021 → w679311 → w536922 → w308975 → w112911 →
    w080034

def w311547 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : w219925 K E g) (m' : w219925 L E' g), m.v703907 → m'.v703907 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      (∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L))) →
      m'.w309385 = ((finrank K L : ℝ) : EReal) * m.w309385

def w095605 : Prop :=
  w258655 → w049109 → w082032 →
    w311547

def w873624 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (m : w219925 L (w508860 hM ρ) g),
    w360040 hM ρ s τ σ ε → w350999 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ volume (w997552 τ M \ U) = 0 ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = w248793 hM m s τ σ ε u) ∧
      (∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ w997552 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2) ∧
      ∀ᵐ z : Fin g → ℂ,
        ∑' u : {u // u ∈ U ∩ w997552 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
          ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def w860365 : Prop :=
  w665666 → w559888 → w873624

def w068396 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (m : w219925 L (w508860 hM ρ) g) (c : ℂ),
    w360040 hM ρ s τ σ ε → ρ (X (w450659 hM)) ≠ 0 →
    (∀ᵐ z, w248793 hM m s τ σ ε z = c) →
    m.w484065 s = (‖c‖₊ : ENNReal) ^ 2 * volume (w997552 τ M)

def w399786 : Prop :=
  w580449 → w701178 → w873624 → w663668 →
    w288396 → w068396

def w761799 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
    w137641 τ → w099430 L i τ M F ρ →
    ∀ P ∈ RingHom.ker ρ, aeval (fun c => w944897 hM ρ c) P = 0

def w816735 : Prop :=
  w539907 → w122312 → w761799

def w039928 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ s : L →+* ℂ,
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
            (ε : w935068 g M → ℂ), w360040 hM ρ s τ' σ ε

def w258766 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ (m m' : w219925 L (w508860 hM ρ) g) (a : L),
          a ≠ 0 → m.v489398 = algebraMap L (w508860 hM ρ) a • m'.v489398 → m'.v703907 →
          m.v703907

def w015562 : Prop :=
  w039928 → w979603 → w897726 → w572592 →
    w122312 → w068396 → w258766

def w732170 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m m' : w219925 L (w508860 hM ρ) g,
          m'.v703907 → m.w379608 m' → ∀ s : L →+* ℂ, m.w484065 s = m'.w484065 s

def w710166 : Prop :=
  w039928 → w979603 → w897726 → w572592 →
    w122312 → w068396 → w732170

def w788153 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m m' : w219925 L (w508860 hM ρ) g,
          m.v703907 → m'.v703907 →
          ∃ a : L, a ≠ 0 ∧ m.v489398 = algebraMap L (w508860 hM ρ) a • m'.v489398

def w314955 : Prop :=
  w678518 → (∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    w762149 g M hM) → w761930 → w518047 → w854238 →
    w788153

def w672287 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m m' : w219925 L (w508860 hM ρ) g,
          m.v703907 → m'.v703907 → m.w309385 = m'.w309385

def w705227 : Prop :=
  w788153 → w882261 → w646495 → w433135 → w732170 →
    w686035 → w185952 → w815007 → w672287

def w647700 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K),
    A.w624199 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.w428201 w) → ∃ m : w219925 K A.v777681 A.dim, m.v703907 ∧
      ∃ h : ℝ, m.w309385 = (h : EReal)

def w568448 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K),
    A.w624199 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.w428201 w) → ∀ m m' : w219925 K A.v777681 A.dim,
      m.v703907 → m'.v703907 → m.w309385 = m'.w309385

end w439130.w611278
