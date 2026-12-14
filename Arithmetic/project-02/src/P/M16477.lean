import Mathlib

noncomputable section

namespace w439130.w902588

open IntermediateField Module
open scoped NNReal

def w553964 (x : ℝ≥0) : ℝ := -Real.log x

section Local
variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def w430315 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ a : Fin r → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

def v885827 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ w430315 b ν e

variable (Ω) in
def w907786 (ν : V → ℝ≥0) (e : Fin r → V) : ℝ≥0 := ⨅ g : Matrix.SpecialLinearGroup (Fin r) Ω, ∏ i, ν (∑ j, g.1 i j • e j)

open Classical in
def v929462 (W : Submodule Ω V) : Fin (finrank Ω W) → V :=
  if _h : Module.Finite Ω W then fun i => (finBasis Ω W i).1 else 0

def drop (ν ν' : V → ℝ≥0) (W : Submodule Ω V) : ℝ := w553964 (w907786 Ω ν (v929462 W)) - w553964 (w907786 Ω ν' (v929462 W))

def v687809 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) (y : V') : ℝ≥0 := sInf {s | ∃ v ∈ W, f v = y ∧ ν v = s}

def v386819 (b : Valuation Ω ℝ≥0) (A : Set V) (v : V) : ℝ≥0 :=
  sInf {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}

end Local

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure v696127 : Prop where
  char : CharZero L
  w861047 : IsAlgClosed L
  closed : IsAlgClosed Ω
  trans : Transcendental L t
  alg : Algebra.IsAlgebraic L⟮t⟯ Ω

def w267866 : Type := {b : Valuation Ω ℝ≥0 // (∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1) ∧
  (w553964 (b t) = -1 ∨ ∃ c : L, w553964 (b (t - algebraMap L Ω c)) = 1)}

def v752461 : Type := {N : IntermediateField L⟮t⟯ Ω // FiniteDimensional L⟮t⟯ N}

variable {L t}

def w267866.w492574 (b : w267866 L t) (γ : Ω → Ω) (b' : w267866 L t) : Prop := ∀ a, b'.1 a = b.1 (γ a)

def w267866.w694117 (N : v752461 L t) (b b' : w267866 L t) : Prop := ∀ a ∈ N.1, b.1 a = b'.1 a

def w267866.v791575 (N : v752461 L t) (b : w267866 L t) : ℝ := sInf {s | 0 < s ∧ ∃ w ∈ N.1, w553964 (b.1 w) = s}

def w181039 (p : w267866 L t → Prop) : Prop := ∃ a : Ω, a ≠ 0 ∧ ∀ b : w267866 L t, b.1 a = 1 → p b

def v114827 (φ : w267866 L t → ℝ) : Prop := (∃ N, ∀ b b', w267866.w694117 N b b' → φ b = φ b') ∧ w181039 fun b => φ b = 0

open Classical in
structure w831784 (I : (w267866 L t → ℝ) → ℝ) : Prop where
  add : ∀ φ ψ, v114827 φ → v114827 ψ → I (φ + ψ) = I φ + I ψ
  smul : ∀ (c : ℝ) φ, v114827 φ → I (c • φ) = c * I φ
  nonneg : ∀ φ, v114827 φ → 0 ≤ φ → 0 ≤ I φ
  place : ∀ (N : v752461 L t) b, I (fun b' => if w267866.w694117 N b b' then b.v791575 N else 0) = 1 / finrank L⟮t⟯ N.1

def v463997 : (w267866 L t → ℝ) → ℝ := Classical.epsilon w831784

variable {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

def v801307 (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ (γ : Ω ≃ₐ[N.1] Ω) b b', b.w492574 γ b' → ∀ a : Fin r → Ω, ν b' (∑ i, a i • e i) = ν b (∑ i, γ (a i) • e i)

def w092911 (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) : Prop := (∀ b, v885827 b.1 (ν b) W) ∧
  ∃ (N : v752461 L t) (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ v801307 N ν e ∧
    w181039 fun b => w430315 b.1 (ν b) e

def w180682 (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) : ℝ := v463997 fun b => w553964 (w907786 Ω (ν b) (v929462 W))

def w525959 (ν : w267866 L t → V → ℝ≥0) (v : V) : ℝ := v463997 fun b => w553964 (ν b v)

def w961709 (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ) : Prop :=
  ∀ W' ≤ W, -(a * (finrank Ω W - finrank Ω W' : ℝ)) ≤ w180682 ν W - w180682 ν W'

end w439130.w902588
