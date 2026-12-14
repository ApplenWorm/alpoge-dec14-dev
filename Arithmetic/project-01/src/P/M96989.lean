import P.M53059
import P.M01580
import P.M80446
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.C
open MvPolynomial w439130.V.w618655 w439130.v734797
open E291425 (w687479)
open w955610 (v818239)
open Fintype (card)
noncomputable section

abbrev w386578 (γ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → Prop
abbrev w387038 (γ τ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → MvPolynomial τ Ω
def w108942 {γ : Type} (g : ℕ) (P : w386578 γ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ g ∧ (∀ i, v992012 g (Y i)) ∧ ∀ (Ω : Type) [Field Ω] (c : γ → Ω), P Ω c ↔ w721449 Y c
def v921748 {γ τ : Type} (g : ℕ) (p : w387038 γ τ) : Prop := ∃ R : MvPolynomial (τ ⊕ γ) ℤ, v992012 g R ∧
  ∀ (Ω : Type) [Field Ω] (c : γ → Ω), p Ω c = aeval (Sum.elim X fun j => C (c j)) R
def w676138 {Ω : Type} [Field Ω] {N e : ℕ} (c : (Fin (N + 1) → Fin (e + 1)) → Ω) : MvPolynomial (Fin (N + 1)) Ω :=
  ∑ μ, c μ • w901613.w544947 Ω N e μ

structure w459411 : Prop where
  mono : ∀ {γ τ g g'} {p : w387038 γ τ}, g ≤ g' → v921748 g p → v921748 g' p
  var : ∀ {γ τ} (t : τ), v921748 (γ := γ) 1 fun _ _ _ => X t
  par : ∀ {γ τ} (j : γ), v921748 (τ := τ) 1 fun _ _ c => C (c j)
  one : ∀ {γ τ}, v921748 (γ := γ) (τ := τ) 0 fun _ _ _ => 1
  sub : ∀ {γ τ g} {p q : w387038 γ τ}, v921748 g p → v921748 g q → v921748 (g + 1) fun Ω _ c => p Ω c - q Ω c
  mul : ∀ {γ τ g g'} {p q : w387038 γ τ}, v921748 g p → v921748 g' q → v921748 (g + g') fun Ω _ c => p Ω c * q Ω c
  pow : ∀ {γ τ g} {p : w387038 γ τ} (k : ℕ), v921748 g p → v921748 (k * g) fun Ω _ c => p Ω c ^ k
  sum : ∀ {γ τ ι : Type} [Fintype ι] {g} {p : ι → w387038 γ τ}, (∀ i, v921748 g (p i)) → v921748 (g + card ι) fun Ω _ c => ∑ i, p i Ω c
  det : ∀ {γ τ ι : Type} [Fintype ι] [DecidableEq ι] {g} {p : ι → ι → w387038 γ τ}, (∀ i j, v921748 g (p i j)) →
    v921748 (card ι * (g + card ι)) fun Ω _ c => (Matrix.of fun i j => p i j Ω c).det
  bind : ∀ {γ τ τ' g g'} {p : w387038 γ τ} {q : τ → w387038 γ τ'}, v921748 g p → (∀ t, v921748 g' (q t)) →
    v921748 (g * (g' + 2)) fun Ω _ c => bind₁ (fun t => q t Ω c) (p Ω c)
  w676138 : ∀ {γ N e} (j : (Fin (N + 1) → Fin (e + 1)) → γ), v921748 ((e + 2) ^ (N + 2)) fun _ _ c => w676138 (c ∘ j)
structure w396564 : Prop where
  mono : ∀ {γ g g'} {P : w386578 γ}, g ≤ g' → w108942 g P → w108942 g' P
  iff : ∀ {γ g} {P Q : w386578 γ}, (∀ (Ω : Type) [Field Ω] c, P Ω c ↔ Q Ω c) → w108942 g P → w108942 g Q
  zero : ∀ {γ τ g} {p : w387038 γ τ}, v921748 g p → w108942 g fun Ω _ c => p Ω c = 0
  ne : ∀ {γ τ : Type} [Fintype τ] {g} {p : w387038 γ τ}, v921748 g p → w108942 (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0
  and : ∀ {γ g g'} {P Q : w386578 γ}, w108942 g P → w108942 g' Q → w108942 (g + g') fun Ω _ c => P Ω c ∧ Q Ω c
  all : ∀ {γ ι : Type} [Fintype ι] {g} {P : ι → w386578 γ}, (∀ i, w108942 g (P i)) → w108942 (card ι * g) fun Ω _ c => ∀ i, P i Ω c
  ex : ∀ {γ ι : Type} [Fintype ι] {g} {P : w386578 (γ ⊕ ι)}, w108942 g P → w108942 (g + card ι) fun Ω _ c => ∃ y, P Ω (Sum.elim c y)
  w876644 : ∀ {γ γ' g} {P : w386578 γ} (j : γ → γ'), w108942 g P → w108942 g fun Ω _ c => P Ω (c ∘ j)
def w007594 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : w386578 (Option γ)) (c : γ → w687479) (H : ℝ), card γ ≤ g → w108942 g P → 1 ≤ H →
  (∀ j, v818239 ![1, c j] ≤ H) → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra w687479 Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap w687479 Ω (c j)) → IsAlgebraic w687479 a) →
  ∃ s : Finset w687479, s.card ≤ T 6 g ∧ (∀ a ∈ s, v818239 ![1, a] ≤ (T 6 g : ℕ) * H) ∧ ∀ a, P w687479 (fun o => o.elim a c) → a ∈ s
def w447711 : Prop := ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (g : ℕ) (P : w386578 (γ ⊕ ι)) (E : w386578 (ι ⊕ ι)) (c : γ → w687479) (H : ℝ),
  card γ + card ι ≤ g → w108942 g P → w108942 g E → 1 ≤ H → (∀ j, v818239 ![1, c j] ≤ H) →
  (∀ (Ω : Type) [Field Ω], Equivalence fun x y => E Ω (Sum.elim x y)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra w687479 Ω] (x : ι → Ω), P Ω (Sum.elim (algebraMap w687479 Ω ∘ c) x) →
    ∃ y : ι → w687479, E Ω (Sum.elim x (algebraMap w687479 Ω ∘ y))) →
  ∀ x, P w687479 (Sum.elim c x) → ∃ y, E w687479 (Sum.elim x y) ∧ ∀ i, v818239 ![1, y i] ≤ (T 20 g : ℕ) * H
def w312445 : Prop := ∀ (γ ι K : Type) [Fintype γ] [Fintype ι] [Field K] [NumberField K] (g : ℕ) (P : w386578 (γ ⊕ ι)) (c : γ → K)
  (σ : K →+* w687479) (x : ι → w687479), card ι ≤ g → w108942 g P → P w687479 (Sum.elim (σ ∘ c) x) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra K E) (y : ι → E), Module.finrank K E ≤ T 8 g ∧ P E (Sum.elim (algebraMap K E ∘ c) y)

end
end w456828.C
