import P.M04239
import P.M57357

noncomputable section

namespace w439130.w902588.w647378

open Module IntermediateField
open scoped Classical

set_option linter.unusedVariables false

section
variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F]

def Flat (d : Derivation ℤ Ω Ω) : Prop := ∃ a : Derivation ℤ F F, w076961 d a ∧ ∀ P : w877358 Ω F, P.v494659 0 (a P.v901826)

def v113175 (σ : Ω → Ω) : Prop := ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)

def w900565 [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) : Prop := ∀ c : ℂ, d (algebraMap ℂ Ω c) = 0

def v746011 (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range a).filter fun p => a * p.1 + b * p.2 ≤ a * b

def w284285 (a b : ℕ) (c : ℕ × ℕ → Ω) : MvPolynomial (Fin 2) Ω :=
  .X 1 ^ a + ∑ p ∈ v746011 a b, .C (c p) * .X 0 ^ p.1 * .X 1 ^ p.2

def w457638 (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

structure w486150 (a b : ℕ) (c : ℕ × ℕ → Ω) (x y : F) (P : w877358 Ω F) : Prop where
  eq : MvPolynomial.aeval ![x, y] (w284285 a b c) = 0
  gen : adjoin Ω {x, y} = ⊤
  pole : P.v121985 x = -a ∧ P.v121985 y = -b
  reg : ∀ Q : w877358 Ω F, Q ≠ P → Q.v494659 0 x ∧ Q.v494659 0 y

end

def w723644 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K],
  (∀ (ι : Type) (y : ι → Ω), IsTranscendenceBasis K y → ∀ (d : Derivation ℤ K Ω) (v : ι → Ω),
    ∃! d' : Derivation ℤ Ω Ω, (∀ c, d' (algebraMap K Ω c) = d c) ∧ ∀ i, d' (y i) = v i) ∧
  ∀ x : Ω, IsAlgebraic K x ↔ ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω c) = 0) → d x = 0

def w836612 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (k' : Type) [Field k']
  [IsAlgClosed k'] (i : k →+* k'), ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (j : F →+* F'), w856400 i j

def w707138 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), w856400 i j →
  w030724 k' F' ∧ w236986 k' F' = w236986 k F ∧ (∀ x, Transcendental k x → Transcendental k' (j x)) ∧
  (∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)) ∧
  (∀ P' : w877358 k' F', (∃ P : w877358 k F, ∀ f, P'.v121985 (j f) = P.v121985 f) ∨ ∀ f, P'.v494659 0 (j f)) ∧
  (∀ P : w877358 k F, ∃! P' : w877358 k' F', ∀ f, P'.v121985 (j f) = P.v121985 f) ∧
  (∀ (E : v211053 k F) (E' : v211053 k' F'), (∀ P P', (∀ f, P'.v121985 (j f) = P.v121985 f) → E' P' = E P) →
    (∀ P', (∀ f, P'.v494659 0 (j f)) → E' P' = 0) → w169090 k' E' = .span k' (j '' w169090 k E)) ∧
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k'), w076961 d a →
    (∀ c, d' (i c) = i (d c)) → ∃ a' : Derivation ℤ F' F', w076961 d' a' ∧ ∀ f, a' (j f) = j (a f)

def w747674 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), w856400 i j →
  ∀ X : Frame k F, ∃ X' : Frame k' F', X'.x = j X.x ∧ (∀ f, X'.D (j f) = j (X.D f)) ∧
    ∀ n, X'.R n 0 = .span k' (j '' X.R n 0)

def w858723 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), w856400 i j →
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), w076961 d a →
    w076961 d' a' → (∀ f, a' (j f) = j (a f)) →
      ((∀ P : w877358 k F, P.v494659 0 (a P.v901826)) ↔ ∀ P : w877358 k' F', P.v494659 0 (a' P.v901826)) ∧
      ∀ (X : Frame k F) (X' : Frame k' F'), X'.x = j X.x → ∀ q ∈ X.R 2 0, w076561 X' a' (j q) = i (w076561 X a q)

def w476736 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), w856400 i j →
  ∀ f : F', (∀ (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), w076961 d' a' →
    (∀ f₀, a' (j f₀) = 0) → a' f = 0) → f ∈ Set.range j

def w541819 : Prop := w707138 ∧ w747674 ∧ w858723 ∧ w476736

def w896791 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), w856400 i j →
  ∀ (σ : k ≃+* k) (τ : k' ≃+* k'), (∀ c, τ (i c) = i (σ c)) → v113175 F σ → v113175 F' τ

def v745445 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), w856400 i j →
  2 ≤ w236986 k F → ∀ (σ : k ≃+* k) (j' : F →+* F'), w856400 (i.comp σ.toRingHom) j' → v113175 F σ

def w451606 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (f : F), ∃ s : Finset k,
  ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) →
    ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧ j f = f

def w620019 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [w030724 Ω F] (Ω' F' : Type) [Field Ω']
  [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω') (j : F →+* F'),
  w856400 i.toRingHom j → ∀ μ ∈ w265185 Ω F, ∀ σ : Ω' ≃ₐ[ℂ] Ω', i μ ∈ w265185 Ω' F' ∧ (v113175 F' σ → σ (i μ) = i μ)

def v860484 : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Derivation ℤ A A), ∃ E : A →+* PowerSeries A,
  ∀ f n, PowerSeries.coeff n (E f) = ((n.factorial : ℚ)⁻¹) • a^[n] f

def w492574 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [w030724 Ω F], 2 ≤ w236986 Ω F →
  ∀ d, w900565 d → Flat F d → ∀ μ ∈ w265185 Ω F, d μ = 0

def w868698 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] (t : Ω), v696127 L t → ∀ (K : IntermediateField ℂ Ω) (r : ℕ),
  Algebra.trdeg ℂ K = (r + 1 : ℕ) → (∃ x ∈ K, Transcendental L x) →
    ∃ (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω), (d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0) ∧
      (∀ i, w900565 (d i) ∧ d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c') ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), (∀ x ∈ K, c₀ * d₀ x + ∑ i, c i * d i x = 0) → c₀ = 0 ∧ c = 0

def v398232 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F) (ι : Type) [Fintype ι]
  (d : ι → Derivation ℤ k k) (a : ι → Derivation ℤ F F), 2 ≤ w236986 k F → Fintype.card ι + 3 = 3 * w236986 k F →
  (∀ i, w076961 (d i) (a i)) →
    ((∀ c : ι → k, Flat F (∑ i, c i • d i) → c = 0) ↔ ∀ q ∈ X.R 2 0, (∀ i, w076561 X (a i) q = 0) → q = 0)

def w016665 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F),
  3 ≤ w236986 k F → w546972 X → ∀ j : F ≃ₐ[k] F, j = 1

def w353198 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g → 2 ≤ g →
  ∀ σ : Ω ≃+* Ω, (∀ μ ∈ w265185 Ω F, σ μ = μ) → v113175 F σ

def v220638 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
  v696127 L t → ∀ N : v752461 L t, (∀ j : F ≃ₐ[Ω] F, j = 1) → (∀ γ : Ω ≃ₐ[N.1] Ω, v113175 F γ) →
    ∃ C : v861911 L F t, C.N = N

def w351413 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (M E : IntermediateField K Ω),
  (M ≤ E → E.FG → M.FG) ∧ (IsAlgClosed Ω → ∀ x : Ω, (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)

def w739280 : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b →
  2 * (v746011 a b).card = (a - 1) * (b - 1) + 2 * (a + b) ∧ ∃ (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)),
    c (b, 0) ≠ 0 ∧ (a - 1) * (b - 1) ≤ 2 * Z.card ∧ ∀ p ∈ Z, w457638 (w284285 a b c) p

def w313484 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℂ) (p : ι → ℂ),
  (∀ l, MvPolynomial.eval p (f l) = 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω) (x : ι → Ω)
    (s : ℕ), (∀ l, MvPolynomial.aeval x (f l) = 0) ∧
    (∀ h : MvPolynomial ι ℂ, MvPolynomial.aeval x h = 0 → MvPolynomial.eval p h = 0) ∧
    Algebra.IsAlgebraic (adjoin ℂ (Set.range x)) Ω ∧ Algebra.trdeg ℂ Ω = s ∧ Fintype.card ι ≤ s + Fintype.card κ

def w896968 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (a b : ℕ) (c : ℕ × ℕ → k),
  2 ≤ a → 2 ≤ b → a.Coprime b → c (b, 0) ≠ 0 →
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : w030724 k F) (x y : F) (P : w877358 k F), w486150 F a b c x y P

def w878431 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (a b : ℕ) (c : ℕ × ℕ → k)
  (x y : F) (P : w877358 k F), 2 ≤ a → 2 ≤ b → a.Coprime b → w486150 F a b c x y P →
    ∀ Z : Finset (Fin 2 → k), (∀ p ∈ Z, w457638 (w284285 a b c) p) → 2 * (w236986 k F + Z.card) ≤ (a - 1) * (b - 1)

def w978068 : Prop := ∀ g a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → 2 * g ≤ (a - 1) * (b - 1) →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F) (_ : w030724 Ω F) (c : ℕ × ℕ → Ω)
    (x y : F) (P : w877358 Ω F) (s : ℕ), w486150 F a b c x y P ∧ w236986 Ω F ≤ g ∧ Algebra.trdeg ℂ Ω = s ∧
      g + a + b ≤ s ∧ Algebra.IsAlgebraic (adjoin ℂ (c '' v746011 a b)) Ω

def w871000 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : w030724 Ω F) (X : Frame Ω F) (s : ℕ), w236986 Ω F = g ∧ Algebra.trdeg ℂ Ω = s ∧
    ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, w900565 d → w076961 d a → w076561 X a q = 0) → q = 0

def w934074 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : w030724 Ω F), w236986 Ω F = g ∧ Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ) ∧
    ∀ d : Derivation ℤ Ω Ω, w900565 d → Flat F d → d = 0

def w049317 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [w030724 Ω F], 2 ≤ w236986 Ω F →
  Algebra.trdeg ℂ Ω = (3 * w236986 Ω F - 3 : ℕ) → (∀ d : Derivation ℤ Ω Ω, w900565 d → Flat F d → d = 0) →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω')
    (j j' : F →+* F'), w856400 i.toRingHom j → w856400 e.toRingHom j' → Set.range i = Set.range e

def v791991 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [w030724 Ω F], 2 ≤ w236986 Ω F →
  ∀ σ : ℕ → Ω ≃ₐ[ℂ] Ω, (∀ n, v113175 F (σ n)) →
    ∃ (Ω' F' : Type) (_ : Field Ω') (_ : Field F') (_ : Algebra ℂ Ω') (_ : Algebra Ω' F') (_ : IsAlgClosed Ω')
      (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), w856400 i.toRingHom j ∧ w856400 e.toRingHom j' ∧
        ∀ μ μ', e μ = i μ' → {n | σ n μ = μ'}.Infinite

def w652880 : Prop := w723644
def w224429 : Prop := w325526 → w836612
def w009079 : Prop := w325526 → w707138
def w647219 : Prop := w325526 → w707138 → w747674
def w749943 : Prop := w325526 → w707138 → w747674 → w858723
def w769297 : Prop := w325526 → w723644 → w707138 → w476736
def w177464 : Prop := w325526 → w541819 → w896791
def w135624 : Prop := w325526 → w723644 → w541819 → v745445
def w024683 : Prop := w325526 → w451606
def w793294 : Prop := w541819 → w620019
def w233880 : Prop := v860484
def w171898 : Prop := w325526 → v860484 → w492574
def w135151 : Prop := w723644 → w868698
def w486822 : Prop := w325526 → v436139 → v398232
def w417878 : Prop := w325526 → v436139 → w016665
def w587655 : Prop := v745445 → w451606 → w353198
def w801575 : Prop := w325526 → w451606 → v220638
def w904209 : Prop := w325526 → v436139 → Core → w836612 → w541819 → w896791 → w620019 → w492574 → w868698 →
  v398232 → w016665 → w353198 → v220638 → v475981
def w613088 : Prop := w351413
def w537112 : Prop := w325526 → v436139 → w723644 → w451606 → w620019 → w492574 → w351413 → w080846
def w578614 : Prop := w739280
def w849706 : Prop := w313484
def w735283 : Prop := w325526 → w896968
def w899720 : Prop := w325526 → w878431
def w107013 : Prop := w739280 → w313484 → w896968 → w878431 → w351413 → w978068
def w719665 : Prop := w325526 → v436139 → w723644 → w978068 → w871000
def w141488 : Prop := w325526 → v436139 → w723644 → v398232 → w871000 → w934074
def w350543 : Prop := w325526 → v436139 → w723644 → w541819 → v398232 → w049317
def w501271 : Prop := w325526 → v791991
def w156166 : Prop := v745445 → w934074 → w049317 → v791991 → w453361

end w439130.w902588.w647378
