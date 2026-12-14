import P.M16477
import P.M93737

noncomputable section

namespace w439130.w902588

open IntermediateField Module
open scoped NNReal

structure w241710 (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0) : Prop where
  sub : ∀ (ν : V → ℝ≥0) W W', v885827 b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      w430315 b ν (Fin.append e e')
  w267048 : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), w430315 b ν e →
    w907786 Ω ν (fun i => ∑ j, g i j • e j) = b g.det
  common : ∀ (ν ν' : V → ℝ≥0) W, v885827 b ν W → v885827 b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ w430315 b ν e ∧ w430315 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, w553964 (b (c i))
  inter : ∀ (ν ν' : V → ℝ≥0) W, v885827 b ν W → v885827 b ν' W → v885827 b (ν ⊔ ν') W
  w799526 : ∀ (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') W, v885827 b ν W → v885827 b (v687809 ν f W) (W.map f) ∧
    ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = v687809 ν f W y
  w028512 : ∀ (ν ν' : V → ℝ≥0) W W' (c : ℝ≥0), v885827 b ν W → v885827 b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * w553964 c ≤ drop ν ν' W'
  w615821 : ∀ (ν ν' : V → ℝ≥0) W (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    v885827 b ν W → v885827 b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, w553964 (c j) - w553964 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure w476863 : Prop where
  w327158 : w831784 (v463997 (L := L) (t := t))
  map₂ : ∀ (f : ℝ → ℝ → ℝ) (φ ψ : w267866 L t → ℝ), f 0 0 = 0 → v114827 φ → v114827 ψ → v114827 fun b => f (φ b) (ψ b)
  both : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b
  off : ∀ (N : v752461 L t) (b : w267866 L t), w181039 fun b' => ¬w267866.w694117 N b b'
  finite : ∀ (N : v752461 L t) (p : w267866 L t → Prop), w181039 p →
    ∃ s : Finset (w267866 L t), ∀ b, p b ∨ ∃ b' ∈ s, w267866.w694117 N b b'
  product : ∀ a : Ω, a ≠ 0 → v114827 (fun b : w267866 L t => w553964 (b.1 a)) ∧ v463997 (fun b : w267866 L t => w553964 (b.1 a)) = 0
  move : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : w267866 L t), ∃ b', b.w492574 γ b'
  conj : ∀ (N : v752461 L t) (b b' : w267866 L t), w267866.w694117 N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.w492574 γ b'
  inv : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : w267866 L t → ℝ), v114827 φ → (∀ b b', b.w492574 γ b' → ψ b = φ b') →
    v114827 ψ ∧ v463997 ψ = v463997 φ
  residue : ∀ (b : w267866 L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1
  w405995 : ∀ (N : v752461 L t) (b : w267866 L t), 0 < b.v791575 N ∧ (∃ w ∈ N.1, w553964 (b.1 w) = b.v791575 N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, w553964 (b.1 a) = n * b.v791575 N
  level : ∀ (N : v752461 L t) (s : Finset Ω), ∃ N' : v752461 L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧ IsGalois L⟮t⟯ N'.1
  w683356 : ∀ N : v752461 L t, w030724 L N.1 ∧ ∃ π : w267866 L t → w877358 L N.1, Function.Surjective π ∧
    (∀ b b', π b = π b' ↔ w267866.w694117 N b b') ∧ (∀ b (a : N.1), w553964 (b.1 a) = (π b).v121985 a * b.v791575 N) ∧
    (∀ ψ : w877358 L N.1 →₀ ℝ, v114827 (fun b => ψ (π b) * b.v791575 N) ∧
      v463997 (fun b => ψ (π b) * b.v791575 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1) ∧
    ∀ X : Frame L N.1, (X.x : Ω) = t → ∀ b, X.K (π b) * b.v791575 N = 1 - b.v791575 N + 2 * min 0 (w553964 (b.1 t))
  w050328 : ∀ (N N' : v752461 L t) (b : w267866 L t) (w : Ω), w ∈ N.1 → w553964 (b.1 w) = b.v791575 N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.w492574 γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧ (∀ a ∈ N'.1, ∃ n : ℤ, w553964 (b.1 a) = n * w553964 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.w492574 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

structure w359346 (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    [AddCommGroup V''] [Module Ω V''] : Prop where
  sub : ∀ (ν : w267866 L t → V → ℝ≥0) W W', w092911 ν W → W' ≤ W → w092911 ν W'
  basis : ∀ (ν : w267866 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), w092911 ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → v114827 (fun b => w553964 (w907786 Ω (ν b) e)) ∧
      w180682 ν (.span Ω (Set.range e)) = v463997 (fun b => w553964 (w907786 Ω (ν b) e)) ∧ (∃ N, v801307 N ν e) ∧
        w181039 fun b => w430315 b.1 (ν b) e
  line : ∀ (ν : w267866 L t → V → ℝ≥0) W v, w092911 ν W → v ∈ W → v ≠ 0 →
    v114827 (fun b => w553964 (ν b v)) ∧ w180682 ν (Ω ∙ v) = w525959 ν v
  drop_eq : ∀ (ν ν' : w267866 L t → V → ℝ≥0) W, w092911 ν W → w092911 ν' W →
    v114827 (fun b => drop (ν b) (ν' b) W) ∧ w180682 ν W - w180682 ν' W = v463997 fun b => drop (ν b) (ν' b) W
  w720259 : ∀ (ν : w267866 L t → V → ℝ≥0) (f : V →ₗ[Ω] V') W, w092911 ν W →
    w092911 (fun b => v687809 (ν b) f W) (W.map f) ∧
      w180682 (fun b => v687809 (ν b) f W) (W.map f) = w180682 ν W - w180682 ν (W ⊓ LinearMap.ker f)
  map_le : ∀ (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') W (φ : w267866 L t → ℝ≥0),
    w092911 ν W → w092911 ν' (W.map f) → (∀ b, 0 < φ b) → v114827 (fun b => w553964 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      w180682 ν W - w180682 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * v463997 (fun b => w553964 (φ b)) ≤ w180682 ν' (W.map f)
  w315646 : ∀ (ν : w267866 L t → V → ℝ≥0) A B, w092911 ν (A ⊔ B) → w180682 ν A + w180682 ν B ≤ w180682 ν (A ⊔ B) + w180682 ν (A ⊓ B)
  prod : ∀ (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) W W', w092911 ν W → w092911 ν' W' →
    w092911 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      w180682 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = w180682 ν W + w180682 ν' W'
  small : ∀ (ν : w267866 L t → V → ℝ≥0) W (ε : ℝ), w092911 ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ w180682 ν W / finrank Ω W - ε ≤ w525959 ν v
  bounded : ∀ (ν : w267866 L t → V → ℝ≥0) W, w092911 ν W → ∃ a, w961709 ν W a
  tensor : ∀ (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (w838454 : w267866 L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') W W' a a', w092911 ν W → w092911 ν' W' → w092911 w838454 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', w838454 b (f v v') ≤ ν b v * ν' b v') → w961709 ν W a → w961709 ν' W' a' →
      w961709 w838454 (Submodule.map₂ f W W') (a + a')
  w691511 : ∀ (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : w267866 L t),
    LinearIndependent Ω e → v801307 N ν e → v885827 b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        w430315 b.1 (ν b) fun i => c i • ∑ j, g i j • e j
  sections : ∀ (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → v801307 N ν e → w092911 ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * w180682 ν (.span Ω (Set.range e))

structure w900823 : Prop where
  norm : ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0), w241710 Ω V V' b
  mean : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → w476863 L t
  degree : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ (V V' V'' : Type)
    [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V''] [Module Ω V''],
      w359346 L t V V' V''

end w439130.w902588
