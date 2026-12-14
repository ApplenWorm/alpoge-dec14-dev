module

public import P.M67794

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w648490

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w004295 (v : Fin 3) : Matrix (Fin 2) (Fin 2) (𝓞 L) :=
  !![((1 : ℤ) : 𝓞 L), ((-((v.val + 1 : ℕ) : ℤ) : ℤ) : 𝓞 L); ((0 : ℤ) : 𝓞 L), ((1 : ℤ) : 𝓞 L)]

theorem w734484 (v : Fin 3) : (w004295 (L := L) v).det = 1 := by
  simp [w004295, Matrix.det_fin_two_of]

theorem v935937 {m m' : ℤ} (hmm : ((m : 𝓞 L)) = ((m' : 𝓞 L))) : m = m' := by
  have h2 := congrArg (fun x : 𝓞 L => (x : L)) hmm
  simp only [map_intCast] at h2
  exact_mod_cast h2

theorem w690579 : Pairwise fun v v' : Fin 3 =>
    w004295 (L := L) v 0 0 * w004295 v' 0 1 - w004295 v 0 1 * w004295 v' 0 0 ≠ 0 := by
  intro v v' hvv' heq
  apply hvv'
  have h1 : (((v.val : ℤ) - v'.val : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by
    simp only [w004295] at heq
    simp at heq
    push_cast
    linear_combination heq
  have h2 := v935937 h1
  exact Fin.ext (by omega)

theorem w521549 (v : Fin 3) (i j : Fin 2) : ∃ m : ℤ, |m| ≤ 3 ∧ w004295 (L := L) v i j = (m : 𝓞 L) := by
  have w573381 := v.isLt
  fin_cases i <;> fin_cases j
  · exact ⟨1, by norm_num, by simp [w004295]⟩
  · exact ⟨-((v.val + 1 : ℕ) : ℤ), abs_le.2 ⟨by omega, by omega⟩, by simp [w004295]⟩
  · exact ⟨0, by norm_num, by simp [w004295]⟩
  · exact ⟨1, by norm_num, by simp [w004295]⟩

theorem w693807 (v : Fin 3) (i j : Fin 2) :
    NumberField.house (((w004295 (L := L) v i j : 𝓞 L)) : L) ≤ ((3 : ℕ) : ℝ) := by
  obtain ⟨m, hm, he⟩ := w521549 (L := L) v i j
  have e1 : (((m : 𝓞 L)) : L) = (m : L) := by simp
  rw [he, e1, NumberField.house_intCast]
  have h3 : ((|m| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hm
  push_cast at h3 ⊢
  linarith

theorem w320422 {x : 𝓞 L} (hx : ∀ v : ℤ, 1 ≤ v → v ≤ 3 → x ≠ (v : 𝓞 L)) (v : Fin 3) :
    w004295 v 0 0 * x + w004295 v 0 1 ≠ 0 := by
  intro heq
  have w573381 := v.isLt
  apply hx ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega)
  simp only [w004295] at heq
  simp at heq
  push_cast at heq ⊢
  linear_combination heq

theorem w479442 (ϖ : 𝓞 L) :
    ∃ w357067 : ℕ, ∀ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L) ≤ w357067 := by
  refine ⟨⌈∑ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L)⌉₊, fun τ => ?_⟩
  refine le_trans ?_ (Nat.le_ceil _)
  exact Finset.single_le_sum (f := fun τ : L ≃ₐ[ℚ] L => NumberField.house (((τ • ϖ : 𝓞 L)) : L))
    (fun τ _ => NumberField.house_nonneg _) (Finset.mem_univ τ)

theorem w224038 {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 3 < p) :
    Function.Injective fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : K) : OnePoint K) := by
  intro v v' w920957
  have h1 : (((v.val + 1 : ℕ) : ℤ) : K) = (((v'.val + 1 : ℕ) : ℤ) : K) :=
    OnePoint.coe_injective w920957
  simp only [Int.cast_natCast] at h1
  have h2 := (CharP.natCast_eq_natCast K p).1 h1
  have w573381 := v.isLt
  have hv' := v'.isLt
  have h3 : v.val + 1 = v'.val + 1 := by
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext (by omega)

end w920300.v493898.w648490
