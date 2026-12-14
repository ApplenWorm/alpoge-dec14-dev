import P.M70465
import P.M57357

noncomputable section

namespace w439130.w902588

open IntermediateField Module
open scoped NNReal

def w108889 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W W' : Submodule Ω V), v885827 b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      w430315 b ν (Fin.append e e')

def w426322 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), w430315 b ν e →
    w907786 Ω ν (fun i => ∑ j, g i j • e j) = b g.det

def w791097 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), v885827 b ν W → v885827 b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ w430315 b ν e ∧ w430315 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, w553964 (b (c i))

def w556914 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), v885827 b ν W → v885827 b ν' W → v885827 b (ν ⊔ ν') W

def w182389 : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
  [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V),
    v885827 b ν W → v885827 b (v687809 ν f W) (W.map f) ∧ ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = v687809 ν f W y

def w543734 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W W' : Submodule Ω V) (c : ℝ≥0), v885827 b ν W → v885827 b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * w553964 c ≤ drop ν ν' W'

def w057938 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V) (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    v885827 b ν W → v885827 b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, w553964 (c j) - w553964 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

def w883592 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (P : w877358 L N.1), ∃ b : w267866 L t, ∀ a : N.1, b.1 a ≤ 1 ↔ a ∈ P.R

def w298568 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : v752461 L t)
    (π : w267866 L t → w877358 L N.1) : Prop :=
  Function.Surjective π ∧ (∀ b b', π b = π b' ↔ w267866.w694117 N b b') ∧
    ∀ b (a : N.1), w553964 (b.1 a) = (π b).v121985 a * b.v791575 N

def w935786 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ N : v752461 L t, w030724 L N.1 ∧ ∃ π : w267866 L t → w877358 L N.1, w298568 N π

def w766065 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (π : w267866 L t → w877358 L N.1), w298568 N π → ∀ ψ : w877358 L N.1 →₀ ℝ,
    v114827 (fun b => ψ (π b) * b.v791575 N) ∧
      v463997 (fun b => ψ (π b) * b.v791575 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1

def w922761 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (π : w267866 L t → w877358 L N.1), w298568 N π → ∀ X : Frame L N.1, (X.x : Ω) = t →
    ∀ b, X.K (π b) * b.v791575 N = 1 - b.v791575 N + 2 * min 0 (w553964 (b.1 t))

def w922250 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  w831784 (v463997 (L := L) (t := t))

def w638404 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (f : ℝ → ℝ → ℝ) (φ ψ : w267866 L t → ℝ), f 0 0 = 0 → v114827 φ → v114827 ψ → v114827 fun b => f (φ b) (ψ b)

def w062208 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b

def w071562 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (b : w267866 L t), w181039 fun b' => ¬w267866.w694117 N b b'

def w977303 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (p : w267866 L t → Prop), w181039 p →
    ∃ s : Finset (w267866 L t), ∀ b, p b ∨ ∃ b' ∈ s, w267866.w694117 N b b'

def w826797 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ a : Ω, a ≠ 0 → v114827 (fun b : w267866 L t => w553964 (b.1 a)) ∧ v463997 (fun b : w267866 L t => w553964 (b.1 a)) = 0

def w718754 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : w267866 L t), ∃ b', b.w492574 γ b'

def w992335 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (b b' : w267866 L t), w267866.w694117 N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.w492574 γ b'

def w137112 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : w267866 L t → ℝ), v114827 φ → (∀ b b', b.w492574 γ b' → ψ b = φ b') →
    v114827 ψ ∧ v463997 ψ = v463997 φ

def w880264 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (b : w267866 L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1

def w965877 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (b : w267866 L t), 0 < b.v791575 N ∧ (∃ w ∈ N.1, w553964 (b.1 w) = b.v791575 N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, w553964 (b.1 a) = n * b.v791575 N

def w994757 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N : v752461 L t) (s : Finset Ω), ∃ N' : v752461 L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧
    IsGalois L⟮t⟯ N'.1

def w454994 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (N N' : v752461 L t) (b : w267866 L t) (w : Ω), w ∈ N.1 → w553964 (b.1 w) = b.v791575 N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.w492574 γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧
      (∀ a ∈ N'.1, ∃ n : ℤ, w553964 (b.1 a) = n * w553964 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.w492574 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

def w926366 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (W W' : Submodule Ω V), w092911 ν W → W' ≤ W → w092911 ν W'

def w318912 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), w092911 ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → v114827 (fun b => w553964 (w907786 Ω (ν b) e)) ∧
      w180682 ν (.span Ω (Set.range e)) = v463997 (fun b => w553964 (w907786 Ω (ν b) e)) ∧ (∃ N, v801307 N ν e) ∧
        w181039 fun b => w430315 b.1 (ν b) e

def w355628 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (v : V), w092911 ν W → v ∈ W → v ≠ 0 →
    v114827 (fun b => w553964 (ν b v)) ∧ w180682 ν (Ω ∙ v) = w525959 ν v

def w414119 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν ν' : w267866 L t → V → ℝ≥0) (W : Submodule Ω V), w092911 ν W → w092911 ν' W →
    v114827 (fun b => drop (ν b) (ν' b) W) ∧ w180682 ν W - w180682 ν' W = v463997 fun b => drop (ν b) (ν' b) W

def w369092 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V), w092911 ν W →
    w092911 (fun b => v687809 (ν b) f W) (W.map f) ∧
      w180682 (fun b => v687809 (ν b) f W) (W.map f) = w180682 ν W - w180682 ν (W ⊓ LinearMap.ker f)

def w797572 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V)
    (φ : w267866 L t → ℝ≥0), w092911 ν W → w092911 ν' (W.map f) → (∀ b, 0 < φ b) → v114827 (fun b => w553964 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      w180682 ν W - w180682 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * v463997 (fun b => w553964 (φ b)) ≤
        w180682 ν' (W.map f)

def w375585 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (A B : Submodule Ω V), w092911 ν (A ⊔ B) →
    w180682 ν A + w180682 ν B ≤ w180682 ν (A ⊔ B) + w180682 ν (A ⊓ B)

def w282640 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    w092911 ν W → w092911 ν' W' →
    w092911 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      w180682 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = w180682 ν W + w180682 ν' W'

def w424252 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), w092911 ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ w180682 ν W / finrank Ω W - ε ≤ w525959 ν v

def w209492 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V), w092911 ν W → ∃ a, w961709 ν W a

def w069221 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (w838454 : w267866 L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') (W : Submodule Ω V) (W' : Submodule Ω V') (a a' : ℝ), w092911 ν W → w092911 ν' W' →
    w092911 w838454 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', w838454 b (f v v') ≤ ν b v * ν' b v') → w961709 ν W a → w961709 ν' W' a' →
      w961709 w838454 (Submodule.map₂ f W W') (a + a')

def w043087 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : w267866 L t),
    LinearIndependent Ω e → v801307 N ν e → v885827 b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        w430315 b.1 (ν b) fun i => c i • ∑ j, g i j • e j

def w691668 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → v801307 N ν e → w092911 ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * w180682 ν (.span Ω (Set.range e))

def w637237 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}
    (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  v801307 N ν e ∧ ∀ b : w267866 L t, ∃ g : Matrix (Fin r) (Fin r) Ω, (∀ i j, g i j ∈ N.1) ∧
    w430315 b.1 (ν b) fun i => ∑ j, g i j • e j

def w542163 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), LinearIndependent Ω e →
    v801307 N ν e → w092911 ν (.span Ω (Set.range e)) → ∃ N' : v752461 L t, N.1 ≤ N'.1 ∧ w637237 N' ν e

def w896531 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ N : v752461 L t, ∃ h : ℝ, ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : w267866 L t → V → ℝ≥0) (r : ℕ)
    (e : Fin r → V), 0 < r → LinearIndependent Ω e → w637237 N ν e → w092911 ν (.span Ω (Set.range e)) →
      ∃ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 ∧ w180682 ν (.span Ω (Set.range e)) / r - h ≤ w525959 ν v

def w662699 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), w092911 ν W → finrank Ω W = 2 → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ w180682 ν W / 2 - ε ≤ w525959 ν v


def w041818 : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  (b : Valuation Ω ℝ≥0), w241710 Ω V V' b

def w379270 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → w476863 L t

def w990386 : Prop := w108889

def w921496 : Prop := w426322

def w876451 : Prop := w108889 → w426322 → w791097

def w065274 : Prop := w791097 → w556914

def w847089 : Prop := w108889 → w182389

def w046124 : Prop := w108889 → w426322 → w791097 → w182389 → w543734

def w312671 : Prop := w426322 → w791097 → w057938

def w631128 : Prop := w994757

def w058564 : Prop := w718754

def w623913 : Prop := w325526 → w994757 → w883592

def w144663 : Prop := w325526 → w883592 → w935786

def w539226 : Prop := w325526 → w935786 → w965877

def w265860 : Prop := w325526 → w935786 → w880264

def w554897 : Prop := w325526 → w994757 → w935786 → w992335

def w667670 : Prop := w325526 → w994757 → w935786 → w965877 → w062208

def w993561 : Prop := w994757 → w062208 → w638404

def w933844 : Prop := w325526 → w935786 → w965877 → w071562

def w827311 : Prop := w325526 → w994757 → w935786 → w977303

def w098480 : Prop := w325526 → w994757 → w935786 → w965877 → w977303 → w071562 → w922250

def w557501 : Prop := w325526 → w935786 → w965877 → w071562 → w922250 → w766065

def w641749 : Prop := w325526 → w935786 → w965877 → w922761

def w874261 : Prop := w325526 → w994757 → w935786 → w965877 → w922250 → w766065 → w826797

def w199814 : Prop := w325526 → w994757 → w935786 → w965877 → w718754 → w992335 → w977303 → w922250 → w766065 → w137112

def w001925 : Prop := w325526 → w994757 → w935786 → w965877 → w992335 → w454994

def w164602 : Prop := w041818 → w379270 → w926366

def w419349 : Prop := w041818 → w379270 → w926366 → w318912

def w774632 : Prop := w041818 → w379270 → w926366 → w318912 → w355628

def w263096 : Prop := w041818 → w379270 → w318912 → w414119

def w242441 : Prop := w041818 → w379270 → w318912 → w282640

def w797761 : Prop := w041818 → w379270 → w926366 → w318912 → w414119 → w369092

def w021892 : Prop := w041818 → w379270 → w926366 → w318912 → w369092 → w797572

def w117983 : Prop := w041818 → w379270 → w926366 → w318912 → w282640 → w369092 → w797572 → w375585

def w913891 : Prop := w041818 → w379270 → w926366 → w318912 → w355628 → w209492

def w632124 : Prop := w041818 → w379270 → w043087

def w630285 : Prop := w041818 → w379270 → w325526 → w926366 → w318912 → w043087 → w691668

def w770899 : Prop := w041818 → w379270 → w926366 → w318912 → w043087 → w542163

def w031707 : Prop := w041818 → w379270 → w325526 → w926366 → w318912 → w355628 → w896531

def w484244 : Prop := w041818 → w379270 → w325526 → w926366 → w318912 → w355628 → w542163 → w896531 → w662699

def w926266 : Prop := w041818 → w379270 → w926366 → w318912 → w355628 → w369092 → w209492 → w375585 → w662699 → w424252

def w229676 : Prop := w041818 → w379270 → w926366 → w318912 → w355628 → w369092 → w797572 → w209492 → w424252 → w069221

structure w801733 : Prop where
  sub : w990386
  w448804 : w921496
  common : w876451
  inter : w065274
  w569789 : w847089
  w178049 : w046124
  w355158 : w312671
  level : w631128
  move : w058564
  extend : w623913
  restr : w144663
  w405995 : w539226
  residue : w265860
  conj : w554897
  both : w667670
  map₂ : w993561
  off : w933844
  finite : w827311
  w327158 : w098480
  sum : w557501
  frame : w641749
  product : w874261
  inv : w199814
  w050328 : w001925
  w032686 : w164602
  w500254 : w419349
  w083428 : w774632
  w513232 : w263096
  dProd : w242441
  w271400 : w797761
  w997159 : w021892
  w151278 : w117983
  w658844 : w913891
  w876508 : w632124
  w239689 : w630285
  w018634 : w770899
  w450702 : w031707
  w874641 : w484244
  w379835 : w926266
  w641199 : w229676

end w439130.w902588
