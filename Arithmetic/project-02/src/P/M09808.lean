import P.M71640

noncomputable section

namespace w439130.w902588.Pair

open Module IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def v405209 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (E : v211053 k F)
  (U : Submodule k F), U ≤ w169090 k E → E.v957260 + 2 < 2 * finrank k U → 2 ≤ finrank k U →
    adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} = ⊤

def w187659 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [w030724 k F]
  [w030724 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), w552288 X X' g U →
  2 * g + 1 < finrank k U → ∃ n : ℕ, ∃ p ∈ U ^ n, p.1 ≠ 0 ∧ p.2 = 0

def v155653 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [w030724 k F]
  [w030724 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), w552288 X X' g U →
  2 * g + 1 < finrank k U → ∀ E E', U.map (.fst k F F') ≤ w169090 k E → v810589 (U.map (.snd k F F')) E' →
    ∃ U₁ ≤ U, ∃ E₁ : v211053 k F, finrank k U₁ + 1 = finrank k U ∧ E₁.v957260 + 1 = E.v957260 ∧
      U₁.map (.fst k F F') ≤ w169090 k E₁ ∧ v810589 (U₁.map (.snd k F F')) E'

def w510294 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ), U ≤ X.R 2 0 → 3 * w236986 k F ≤ finrank k U + c + 3 → c + 4 ≤ w236986 k F →
    ∃ E, v810589 U E ∧ 4 * (w236986 k F : ℤ) - 4 - c ≤ E.v957260 ∧ E.v957260 ≤ 4 * (w236986 k F : ℤ) - 4

def w233111 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (U : Submodule k F)
  (E E₀ : v211053 k F), v810589 U E → 2 ≤ finrank k U → ∃ s ∈ U, ∃ s' ∈ U, ∃ Γ : Finset (w877358 k F), s ≠ 0 ∧ s' ≠ 0 ∧
    (Γ.card : ℤ) = E.v957260 ∧ ∀ P ∈ Γ, E₀ P = 0 ∧ P.v121985 s = 1 ∧ P.v121985 s' = 0

def w217432 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ) (Γ : Finset (w877358 k F)), U ≤ X.R 2 0 → 3 * w236986 k F ≤ finrank k U + c + 3 →
  100 ≤ w236986 k F → Γ.card ≤ 4 * w236986 k F → (∀ P ∈ Γ, X.K P = 0) →
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W, (∀ P ∈ Γ, P.v494659 0 w) ∧
      ((∀ P ∈ Γ, P.v494659 1 w) → w = 0)

def v298554 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (s s' : F)
  (Γ : Finset (w877358 k F)) (W : Submodule k F) (n : ℕ), s ≠ 0 → s' ≠ 0 → (∀ P ∈ Γ, P.v121985 s = 1 ∧ P.v121985 s' = 0) →
  Module.Finite k W → (∀ w ∈ W, (∀ P ∈ Γ, P.v494659 0 w) ∧ ((∀ P ∈ Γ, P.v494659 1 w) → w = 0)) →
    (n + 1) * finrank k W ≤ finrank k (Submodule.span k {s, s'} ^ n * W : Submodule k F)

def w376091 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F)
  (U U₁ : Submodule k F) (c : ℕ) (E : v211053 k F), U ≤ X.R 2 0 → U₁ ≤ U → 3 * w236986 k F ≤ finrank k U + c + 3 →
  100 ≤ w236986 k F → v810589 U₁ E → 2 ≤ finrank k U₁ → 4 * (w236986 k F : ℤ) - 4 - c ≤ E.v957260 →
  E.v957260 ≤ 4 * (w236986 k F : ℤ) - 4 →
    96 * (4 * (w236986 k F : ℤ) - 4 - 26 * c) ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F)

def w554572 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [w030724 k F]
  [w030724 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), w552288 X X' g U →
  ∀ c, 3 * g ≤ finrank k U + c + 3 → 100 * c ≤ g → 1000 ≤ g → 400 * g ≤ finrank k (U ^ 100 : Submodule k _)

def v001272 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F) (σ : k ≃+* k),
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : w030724 k F') (X' : Frame k F') (j : F ≃+* F'),
    (∀ c, j (algebraMap k F c) = algebraMap k F' (σ c)) ∧ w236986 k F' = w236986 k F ∧
      ∀ n q, q ∈ X.R n 0 ↔ j q ∈ X'.R n 0

def v100803 : Prop := ∀ (Ω V V' V'' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  [AddCommGroup V''] [Module Ω V''] (b : Valuation Ω ℝ≥0) (A : Set V),
  (∀ (ν : V' → ℝ≥0) (W' : Submodule Ω V') (f : V →ₗ[Ω] V') (s : ℝ≥0), v885827 b ν W' → (∀ v ∈ A, f v ∈ W' ∧ ν (f v) ≤ s) →
    ∀ v ∈ Submodule.span Ω A, ν (f v) ≤ s * v386819 b A v) ∧
  (∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ v ∈ A, ∃ c : Fin r → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • e i) → w430315 b (v386819 b A) e) ∧
  (∀ A₁ : Set V, A ⊆ A₁ → ∀ v ∈ Submodule.span Ω A, v386819 b A₁ v ≤ v386819 b A v) ∧
  ∀ (A' : Set V') (A'' : Set V'') (f : V →ₗ[Ω] V' →ₗ[Ω] V''), (∀ v ∈ A, ∀ v' ∈ A', f v v' ∈ A'') →
    ∀ v ∈ Submodule.span Ω A, ∀ v' ∈ Submodule.span Ω A', v386819 b A'' (f v v') ≤ v386819 b A v * v386819 b A' v'

def v751885 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ N : v752461 L t,
  (∀ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) → v114827 (w824133 N σ)) ∧ (finrank L⟮t⟯ N.1 = 1 → N.v745273 = -2) ∧
  (finrank L⟮t⟯ N.1 ≠ 1 →
    ∃ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) ∧ N.v745273 + 2 ≤ finrank L⟮t⟯ N.1 * v463997 (w824133 N σ))

def v468098 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ (V : Type) [AddCommGroup V]
  [Module Ω V] (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V), w092911 ν W →
  (∀ a ε : ℝ, 0 < ε → 0 ≤ a → (∀ W' ≤ W, w180682 ν W' ≤ 0) →
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - w180682 ν W ∧ w961709 ν U (a + ε)) ∧
  (∀ ν' a, w092911 ν' W → (∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) → w961709 ν W a → w961709 ν' W a) ∧
  (∀ a : ℝ, (∀ v ∈ W, v ≠ 0 → w525959 ν v ≤ a) → w180682 ν W ≤ finrank Ω W * a) ∧ w180682 ν (⊥ : Submodule Ω V) = 0

def v089376 : Prop := w677905 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  LinearIndependent Ω (j ∘ e) ∧ w092911 ν' (.span Ω (Set.range (j ∘ e))) ∧
  w180682 ν' (.span Ω (Set.range (j ∘ e))) = w180682 ν (.span Ω (Set.range e)) ∧
  (∀ v, v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e))) ∧
  (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → w525959 ν' (j v) = w525959 ν v) ∧
  ∀ N' : v752461 L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 → v801307 N' ν e ∧ v801307 N' ν' (j ∘ e)

def w904338 : Prop := w677905 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e => ∀ b,
  Submodule.span Ω (v772921 N σ j ν ν' e b) = both Ω j e ∧ v885827 b.1 (w103188 N σ j ν ν' e b) (both Ω j e) ∧
  drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (w103188 N σ j ν ν' e b) (both Ω j e) = r * w824133 N σ b ∧
  ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ w103188 N σ j ν ν' e b p ∧
    Real.exp (-w824133 N σ b) * w103188 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0)

def w652725 : Prop := w677905 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  w092911 (w103188 N σ j ν ν' e) (both Ω j e) ∧
  w180682 (w103188 N σ j ν ν' e) (both Ω j e) = 2 * w180682 ν (.span Ω (Set.range e)) - r * v463997 (w824133 N σ) ∧
  ∀ J ≤ both Ω j e, ∀ a : ℝ, (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → w525959 ν v ≤ a) →
    w180682 (w103188 N σ j ν ν' e) J + (finrank Ω J - r : ℝ) * v463997 (w824133 N σ) ≤ finrank Ω J * a

def v810778 : Prop := w677905 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  (∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) →
  2 * w180682 ν (.span Ω (Set.range e)) ≤ w180682 (w103188 N σ j ν ν' e) (.span Ω (Set.range fun i => (e i, j (e i)))) ∧
  ∀ W' ≤ Submodule.span Ω (Set.range fun i => (e i, j (e i))), w180682 (w103188 N σ j ν ν' e) W' ≤ 0

def Dual : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, w251271 C d₀ d a₀ a →
  ∃ e : Fin r → F, LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = .span Ω {q | q ∈ C.X.R 2 0 ∧ w076561 C.X a₀ q = 0} ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ c : Fin r → Ω, ∑ l, c l • e l ∈ C.X.R 2 0 ∧ w076561 C.X a₀ (∑ l, c l • e l) = 0 ∧
      ∀ i, w076561 C.X (a i) (∑ l, c l • e l) = c i

def w146031 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (F' : Type) [Field F'] [Algebra Ω F']
  (j : F ≃+* F'), (∃ c ∈ C.N.1, σ c ≠ c) → (∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) →
  ∃ ν' : ℤ → w267866 L t → F' → ℝ≥0,
  (∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → w905897 C.N σ j.toAddEquiv (C.hat n) (ν' n) e ∧
      ∀ q, q ∈ v343061 C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q) ∧
  ∀ (r : ℕ) (e : Fin r → F) (U : Submodule Ω (F × F')) (a : ℝ), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R 2 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → U ≤ both Ω j.toAddEquiv e → w961709 (w103188 C.N σ j.toAddEquiv (C.hat 2) (ν' 2) e) U a →
    ∀ n : ℕ, ∃ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = C.X.R (2 * (n + 1)) 0 ∧ (∀ γ i, C.ρ γ (f i) = f i) ∧
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
      w961709 (w103188 C.N σ j.toAddEquiv (C.hat (2 * (n + 1))) (ν' (2 * (n + 1))) f) (U ^ (n + 1)) ((n + 1) * a)

def w196717 : Prop := w325526 → v405209
def w700125 : Prop := w325526 → v405209 → w187659
def w946554 : Prop := w325526 → w187659 → v155653
def w560689 : Prop := w325526 → w510294
def w287384 : Prop := w325526 → w233111
def w219584 : Prop := w325526 → w217432
def w216668 : Prop := w325526 → v298554
def w800096 : Prop := w325526 → w233111 → w217432 → v298554 → w376091
def w755339 : Prop := w325526 → v155653 → w510294 → w376091 → w554572
def w187602 : Prop := w325526 → v001272
def w254611 : Prop := v100803
def w821645 : Prop := w325526 → w900823 → v751885
def w574815 : Prop := w900823 → v468098
def w554897 : Prop := w900823 → v089376
def w418188 : Prop := w900823 → v100803 → v089376 → w904338
def w237287 : Prop := w900823 → v751885 → v468098 → v089376 → w904338 → w652725
def w173558 : Prop := w900823 → v100803 → v751885 → v468098 → v089376 → w904338 → w652725 → v810778
def w069302 : Prop := w325526 → v436139 → Dual
def w030630 : Prop := w325526 → w900823 → w277282 → v100803 → v468098 → v089376 → w904338 → w652725 → w146031
def w228006 : Prop := w325526 → w900823 → w277282 → v204334 → v028199 → w554572 → v001272 → v751885 → v468098 →
  v089376 → w652725 → v810778 → Dual → w146031 → Core

end w439130.w902588.Pair
