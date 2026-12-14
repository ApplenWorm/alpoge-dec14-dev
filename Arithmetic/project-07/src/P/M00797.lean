module
public import P.M59397

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w300425
open MvPolynomial

variable {K : Type*} [Field K]

def w739475 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 - C α * X 1 - C b, X 0 - C α' * X 1 - C b']

def w663756 (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')),
    C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b'))]

theorem w827537 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    w739475 α α' b b' (w663756 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (w739475 α α' b b').comp (w663756 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [w739475, w663756]
      linear_combination X 0 * hinv
    · simp [w739475, w663756]
      linear_combination X 1 * hinv
  exact congrArg (fun φ => φ G) key

theorem w507775 {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    w663756 α α' b b' (w739475 α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (w663756 α α' b b').comp (w739475 α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [w739475, w663756]
      linear_combination (X 0 + C b) * hinv
    · simp [w739475, w663756]
      linear_combination (X 1 + C b') * hinv
  exact congrArg (fun φ => φ G) key

theorem w940564 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    w739475 α α' b b' (shift b b' G) = w739475 α α' 0 0 G := by
  have key : (w739475 α α' b b').comp (shift b b') = w739475 α α' 0 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [w739475, shift]
  exact congrArg (fun φ => φ G) key

theorem w937318 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    w739475 α α' b b' (rename (Equiv.swap 0 1) G) = w739475 α' α b' b G := by
  simp only [w739475, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w223317 {L : Type*} [Field L] (φ : K →+* L) (α α' b b' : K)
    (G : MvPolynomial (Fin 2) K) :
    map φ (w739475 α α' b b' G) = w739475 (φ α) (φ α') (φ b) (φ b') (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [w739475]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i <;> simp [w739475]

end w300425
end w439130.v648205.w626428
