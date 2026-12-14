import P.M68061
import P.M89270
import P.M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w769078
open Matrix w810138
open w926680 (w576462 w806956 w190434 w860323)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (w613553 g) κ R} {S' T' : Matrix κ (w613553 g) R} {φ φ' : v460876 g R}
variable (F : w387038 Ψ E S S') (F' : w387038 Ψ E' T T')
include F
include F'
end
theorem w536859 (h : w860323) (m : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 m) (w399838.w930260.v836415 9) w399838.w930260.w943200 fun (c : ℕ) => ∀ (ψ e : w427199 m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → w806956 B ψ → w806956 B ψ⁻¹ → w806956 B e → e * e = e →
    w325014 ψ e e → e.rank = 2 * g → ∃ S S', w387038 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      w806956 ((B + 2) ^ c) S ∧ w806956 ((B + 2) ^ c) S' := (h m).v817128 fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, w560602, w531508⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have w456038 : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have w475049 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose w456038).symm
  let P : w613553 (g + g') ≃ w613553 g ⊕ w613553 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have w176867 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : v460876 g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : v460876 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, w456038]
  have w079641 : (fromBlocks σ 0 0 (1 : v460876 g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : v460876 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, w475049]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (w046473 w560602 w617143).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (w046473 w531508 w617143).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [w176867, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [w176867, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) w079641
end w581521.w569026.w769078
