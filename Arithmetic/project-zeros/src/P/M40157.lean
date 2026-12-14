module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import P.M29208

@[expose] public section

namespace w883580.w129986

open NumberField Polynomial

def w110701 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    w238839 (w761053 L) (w844987 L) δ

instance w072781 (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
  have h : @IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) _ _ (CyclotomicField.algebra N ℚ) :=
    inferInstance
  convert h
  exact Subsingleton.elim _ _

instance w056034 (N : ℕ) [NeZero N] : IsGalois ℚ (CyclotomicField N ℚ) :=
  IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)

instance w366224 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

noncomputable def w682963 (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) : ℂ :=
  χ ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N)

end w883580.w129986
