module
public import P.M42899

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module MvPolynomial w351061

def w668485 {K : Type} [Field K] (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

structure w804548 (F : Type) [Field F] (d : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous d
  w863547 : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace w804548

variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d)

def apply (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def w237381 (x : Fin 2 → AlgebraicClosure F) : Fin 2 → AlgebraicClosure F :=
  fun e => aeval x (f.form e)

def v718188 (α : Fin 2 → F) (n : ℕ) : Fin 2 → F := f.apply^[n] α

def w801820 (α : Fin 2 → F) : Prop :=
  ∃ i j : ℕ, i < j ∧ w668485 (f.v718188 α i) (f.v718188 α j) = 0

def w598354 (β : F) : Prop :=
  ∃ γ : Fin 2 → AlgebraicClosure F, γ ≠ 0 ∧
    (f.w237381^[2] γ) 0 = algebraMap F _ β * (f.w237381^[2] γ) 1 ∧ γ 0 ≠ algebraMap F _ β * γ 1

def w014778 (φ : w804548 F d) : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (w014778 φ i) (φ.form e)

def w633258 (β : F) (i : ℕ) : MvPolynomial (Fin 2) F :=
  f.w014778 i 0 - MvPolynomial.C β * f.w014778 i 1

def w689194 (β : F) (i : ℕ) (γ : Fin 2 → AlgebraicClosure F) : Prop :=
  aeval γ (f.w633258 β i) = 0 ∧ ∃ k, aeval γ (pderiv k (f.w633258 β i)) ≠ 0

def w414736 (β : F) : Prop :=
  {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
    ∃ i, f.w689194 β i P.rep}.Infinite

variable [NumberField F]

def w472901 (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  v.valuation F (x 0 - β * x 1) < v.valuation F (x 1)

def w632935 (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  w472901 v β x ∧ ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (x 0 / x 1 - β)

def w064166 (α : Fin 2 → F) (β : F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w472901 v β (f.v718188 α n) ∧
    ∀ m < n, (f.v718188 α m) 0 ≠ β * (f.v718188 α m) 1 → ¬ w472901 v β (f.v718188 α m)

end w804548

def w335246 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : w804548 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.w801820 α →
    f.w598354 β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v, f.w064166 α β n v

def w612956 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : w804548 F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.w801820 α →
    f.w414736 β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v,
      f.w064166 α β n v ∧ w804548.w632935 v β (f.v718188 α n)

def w642999 : Prop :=
  ∀ (f : Polynomial ℤ) (α : ℤ), 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def w069414 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], w368095 F → w335246 F

def w219252 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], w368095 F → w612956 F

def w196664 : Prop := w368095 ℚ → w642999

namespace w804548

variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d)

def w754557 (G : MvPolynomial (Fin 2) F) : Polynomial F := aeval ![Polynomial.X, 1] G

def v449027 (x : Fin 2 → F) : F := x 0 / x 1

def w754587 (β : F) (i : ℕ) (g : Polynomial F) : Prop :=
  g.Monic ∧ g.Separable ∧ g ∣ w754557 (f.w633258 β i) ∧
    (∀ s < i, IsCoprime g (w754557 (f.w633258 β s))) ∧
    ∀ k : ℕ, (f.apply^[k] ![β, 1]) 1 ≠ 0 → g.eval (v449027 (f.apply^[k] ![β, 1])) ≠ 0

variable [NumberField F]

def w433031 (x : Fin 2 → F) : ℝ := Height.logHeight x / finrank ℚ F

def w356246 (v : HeightOneSpectrum (𝓞 F)) (x y : Fin 2 → F) : Prop :=
  v.valuation F (w668485 x y) <
    max (v.valuation F (x 0)) (v.valuation F (x 1)) *
      max (v.valuation F (y 0)) (v.valuation F (y 1))

def w576438 (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w137493 (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1 ∧
      ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (g.eval x)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w182051 (α : Fin 2 → F) (β : F) (i : ℕ) (g : Polynomial F) (n : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (v449027 (f.v718188 α (n - i))) ≤ 1 ∧
      v.valuation F (g.eval (v449027 (f.v718188 α (n - i)))) < 1 ∧
      ∃ m < n, (f.v718188 α m) 0 ≠ β * (f.v718188 α m) 1 ∧ w472901 v β (f.v718188 α m)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end w804548

open w804548

def w643988 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : w804548 F d) (i : ℕ) (x : Fin 2 → F),
    f.apply^[i] x = fun e => eval x (f.w014778 i e)

def w746028 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : Fin 2 → F), x 1 ≠ 0 → ht (v449027 x) = w433031 x

def w683825 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d), ∃ C : ℝ,
    ∀ x : Fin 2 → F, x ≠ 0 → |w433031 (f.apply x) - d * w433031 x| ≤ C

def w940619 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    {P : Projectivization F (Fin 2 → F) | w433031 P.rep ≤ B}.Finite

def w053163 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d), 2 ≤ d → ∃ C : ℝ,
    ∀ y : Fin 2 → F, y ≠ 0 → ∀ n : ℕ, w433031 (f.apply^[n] y) ≤ (d : ℝ) ^ n * (w433031 y + C)

def w112728 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (α : Fin 2 → F),
    2 ≤ d → α ≠ 0 → ¬ f.w801820 α → ∃ c C : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c * (d : ℝ) ^ n ≤ w433031 (f.v718188 α n) ∧ w433031 (f.v718188 α n) ≤ C * (d : ℝ) ^ n

def w216915 : Prop := w683825 → w053163

def w150835 : Prop := w683825 → w940619 → w112728

def w060234 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F),
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ x y : Fin 2 → F, x ≠ 0 → y ≠ 0 →
      (w356246 v x y → w356246 v (f.apply x) (f.apply y)) ∧ (w472901 v β x ↔ w356246 v x ![β, 1])

def v370472 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F), 2 ≤ d →
    f.w598354 β → ∀ D : ℕ, ∃ (i : ℕ) (g : Polynomial F),
      D ≤ g.natDegree ∧ f.w754587 β i g

def w718392 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (β : F), 2 ≤ d →
    f.w414736 β → ∀ D : ℕ, ∃ (i : ℕ) (g h : Polynomial F),
      D ≤ g.natDegree ∧ f.w754587 β i g ∧ w754557 (f.w633258 β i) = g * h ∧ IsCoprime g h

def w550819 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 3) * ht x ≤ w576438 g x + C

def w769660 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 6) * ht x ≤ w137493 g x + C

def w445096 : Prop := ∀ (F : Type) [Field F] [NumberField F], w368095 F → w550819 F

def w935915 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], w550819 F → w769660 F

def w609267 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : w804548 F d) (α : Fin 2 → F) (β : F)
    (i : ℕ) (g : Polynomial F), 2 ≤ d → α ≠ 0 → ¬ f.w801820 α → f.w754587 β i g →
    ∃ C : ℝ, ∀ n ≥ i, f.w182051 α β i g n ≤ C * (n + 1) * (d : ℝ) ^ ((n : ℝ) / 2)

def w611149 : Prop :=
  w643988 → w746028 → w112728 → w060234 → v370472 → w609267 → w445096 →
    w069414

def w889932 : Prop :=
  w643988 → w746028 → w112728 → w718392 → w609267 → w445096 →
    w935915 → w219252

def w059798 : Prop := w335246 ℚ → w642999

end w387988
