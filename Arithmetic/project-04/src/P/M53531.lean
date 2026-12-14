module
public import P.M91011

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F]

def v095923 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

def w546613 (a b c u : Fin 2 → F) : F := v095923 a u * v095923 b c / (v095923 a b * v095923 u c)

def w693082 {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → v095923 (x i) (x j) ≠ 0

def w284211 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  w546613 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))

def w315635 {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, v095923 (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure w247009 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace w247009

variable {δ : ℕ} (f : w247009 F δ)

def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def w504043 (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ v095923 (f.lift^[i] x) (f.lift^[j] x) = 0

def w153270 (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.w504043 P.rep}.encard ≤ B

def v089376 (g : w247009 F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)

def w461013 : Prop := f.w504043 ![0, 1] ∧ f.w504043 ![1, 1] ∧ f.w504043 ![1, 0]

variable [NumberField F]

def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F

def v645707 : Prop :=
  f.w461013 ∧ (∀ g M, f.v089376 g M → g.w461013 → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.w504043 ![t, 1]} = ⊤

end w247009

def choice {δ k : ℕ} (f : w247009 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i

def w113220 {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

variable [NumberField F] {k : ℕ}

def w809933 (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (w284211 x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)

def w287236 (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (w284211 x q)

def w422244 : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : w247009 F δ, f.w153270 B

end w439130.w165611
