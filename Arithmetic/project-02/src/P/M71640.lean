import P.M04239
import P.M57357

noncomputable section

namespace w439130.w902588.Pair

open Module IntermediateField
open scoped NNReal Classical

def v810589 {k F : Type} [Field k] [Field F] [Algebra k F] (U : Submodule k F) (E : v211053 k F) : Prop :=
  U ≤ w169090 k E ∧ ∀ P : w877358 k F, ∃ u ∈ U, u ≠ 0 ∧ P.v121985 u = -E P

structure w552288 {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (X : Frame k F)
    (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')) : Prop where
  w236986 : w236986 k F = g ∧ w236986 k F' = g
  w560302 : IsEmpty (F ≃ₐ[k] F')
  le : U ≤ (X.R 2 0).prod (X'.R 2 0)
  inj : ∀ u ∈ U, u.1 = 0 ∨ u.2 = 0 → u = 0

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)

def w824133 (b : w267866 L t) : ℝ := if ∀ c ∈ N.1, b.1 (σ c) = b.1 c then b.v791575 N else 0

variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def v343061 (e : Fin r → V) : Set V := {v | ∃ g : Fin r → Ω, (∀ i, g i ∈ N.1) ∧ v = ∑ i, g i • e i}

structure w905897 (j : V ≃+ V') (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (e : Fin r → V) : Prop where
  w727026 : ∃ c ∈ N.1, σ c ≠ c
  w144029 : ∀ (c : Ω) v, j (c • v) = σ c • j v
  conj : ∀ b b', b.w492574 σ b' → ∀ v, ν' b (j v) = ν b' v
  ind : LinearIndependent Ω e
  w246212 : w092911 ν (.span Ω (Set.range e))
  w129731 : v801307 N ν e
  value : ∀ b, ∀ v ∈ v343061 N e, ∃ c ∈ N.1, ν b v = b.1 c

def v772921 (j : V ≃+ V') (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (e : Fin r → V) (b : w267866 L t) :
    Set (V × V') :=
  {p | p.1 ∈ v343061 N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1} ∪
    {p | p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
      (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) ≤ Real.exp (-w824133 N σ b)}

def w103188 (j : V ≃+ V') (ν : w267866 L t → V → ℝ≥0) (ν' : w267866 L t → V' → ℝ≥0) (e : Fin r → V) (b : w267866 L t) :
    V × V' → ℝ≥0 := v386819 b.1 (v772921 N σ j ν ν' e b)

def both (Ω : Type) [Field Ω] [Module Ω V] [Module Ω V'] (j : V ≃+ V') (e : Fin r → V) : Submodule Ω (V × V') :=
  (Submodule.span Ω (Set.range e)).prod (.span Ω (Set.range (j ∘ e)))

def w677905 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (_ : v752461 L t) (_ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (_ : V ≃+ V')
    (_ : w267866 L t → V → ℝ≥0) (_ : w267866 L t → V' → ℝ≥0), (Fin r → V) → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (j : V ≃+ V') ν ν'
    (e : Fin r → V), w905897 N σ j ν ν' e → p L Ω t N σ V V' r j ν ν' e

end w439130.w902588.Pair
