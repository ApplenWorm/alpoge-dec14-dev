import Mathlib
import P.M94773
import P.M19542
import P.M63649
import P.M70020
import P.M87296
import P.M06889
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix

variable {g : ℕ}

private lemma w798397 {κ : Type} [Fintype κ] (A B : Matrix κ κ ℤ) :
    w163463 (A * B) = w163463 A * w163463 B := by
  unfold w163463
  exact Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma w397276 {κ : Type} [DecidableEq κ] : w163463 (1 : Matrix κ κ ℤ) = 1 := by
  unfold w163463
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma w964018 (γ : w467740 g) :
    (w163463 γ.1)ᵀ * J (Fin g) ℝ * w163463 γ.1 = J (Fin g) ℝ := by
  have h := congrArg (fun M : v460876 g ℤ => M.map (Int.castRingHom ℝ))
    (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map, map_J] at h
  simpa [w163463] using h

private lemma w510758 (A : v460876 g ℤ) : toR (v886128 A) = w163463 A := by
  ext i j
  simp [toR, v886128, w163463]

theorem w353933 : w736679 := by
  intro g c hc
  obtain ⟨c', hc', w224482⟩ := w314442 g c hc
  obtain ⟨C, hC⟩ := w081541 (w613553 g ⊕ w613553 g) c' hc'
  have hν : (0 : ℝ) < 4 * g + 1 := by positivity
  have key : ∀ γ ∈ {γ : w467740 g | ∃ τ, v354052 c τ ∧ v354052 c (v089970 γ.1 τ)}, ∀ i j,
      |(γ.1 i j : ℝ)| ≤ C * (4 * g + 1) := by
    rintro γ ⟨τ, hτ, w278049⟩ i j
    obtain ⟨hW, -⟩ := w224482 τ hτ
    obtain ⟨hW', -⟩ := w224482 _ w278049
    have hP := ((w650836 _ _ c' (w814766 τ) _ hc' hW).2 (w814766 (v089970 γ.1 τ)) _ hW').2
    set G := w163463 γ.1 with hG
    set H := w163463 (γ⁻¹).1 with hH
    set K := w040329 τ with hK
    have hGH : G * H = 1 := by
      rw [hG, hH, ← w798397, ← w397276]
      exact congrArg (fun γ : w467740 g => w163463 γ.1) (mul_inv_cancel γ)
    have hHG : H * G = 1 := by
      rw [hG, hH, ← w798397, ← w397276]
      exact congrArg (fun γ : w467740 g => w163463 γ.1) (inv_mul_cancel γ)
    obtain ⟨w854892, w680880, -, w026848⟩ := w465531 g
    have hcx : w040329 (v089970 γ.1 τ) = G * K * H := by
      rw [w854892, (w026848 _ (w680880 γ).1).2 τ hτ.1 |>.2.1, w510758, inv_eq_right_inv hGH]
    have hS := w964018 γ
    rw [← hG] at hS
    have w983587 : Hᵀ * J (Fin g) ℝ = J (Fin g) ℝ * G := by
      calc Hᵀ * J (Fin g) ℝ = Hᵀ * ((Gᵀ * J (Fin g) ℝ) * G) := by rw [hS]
        _ = (G * H)ᵀ * J (Fin g) ℝ * G := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℝ * G := by rw [hGH, transpose_one, Matrix.one_mul]
    have h1 : Gᵀ * w814766 (v089970 γ.1 τ) = w814766 τ * H := by
      simp only [w814766, hcx, ← hK]
      calc Gᵀ * -(J (Fin g) ℝ * (G * K * H)) = -((Gᵀ * J (Fin g) ℝ * G) * K * H) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * K) * H := by rw [hS, Matrix.neg_mul]
    have h2 : Hᵀ * w814766 τ = w814766 (v089970 γ.1 τ) * G := by
      simp only [w814766, hcx, ← hK]
      calc Hᵀ * -(J (Fin g) ℝ * K) = -((Hᵀ * J (Fin g) ℝ) * K) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * (G * K * H)) * G := by
            rw [w983587, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, hHG, Matrix.mul_one]
    set A : Matrix (w613553 g ⊕ w613553 g) (w613553 g ⊕ w613553 g) ℤ := fromBlocks 0 (γ⁻¹).1 γ.1 0 with hA
    set P := fromBlocks (w814766 τ) 0 0 (w814766 (v089970 γ.1 τ)) with w799076
    have hR : w163463 A = fromBlocks 0 H G 0 := by
      simp only [hA, hG, hH, w163463, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
    have hcomm : (w163463 A)ᵀ * P = P * w163463 A := by
      rw [hR, w799076, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h1, h2]
    have w181890 : w163463 A * w163463 A = 1 := by
      rw [hR, fromBlocks_multiply]
      simp [hGH, hHG]
    obtain ⟨w831488, -⟩ := w550940 g
    have w557112 : IsUnit P.det := by
      rw [w799076, det_fromBlocks_zero₂₁, (w831488 τ hτ.1).2.2.2.1, (w831488 _ w278049.1).2.2.2.1, mul_one]
      exact isUnit_one
    have w592256 : ((w163463 A)ᵀ * P * w163463 A * P⁻¹).trace ≤ 4 * g + 1 := by
      rw [hcomm, Matrix.mul_assoc P, w181890, Matrix.mul_one, mul_nonsing_inv P w557112, trace_one]
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    have w477261 : P⁻¹ * (w163463 A)ᵀ * P ∈ Submodule.span ℝ (w163463 '' {A}) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul P w557112, Matrix.one_mul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ rfl)
    have hb := hC P _ _ {A} hP hν (by rintro B rfl; exact w592256) A rfl w477261 (Sum.inr i) (Sum.inl j)
    simpa [hA] using hb
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (4 * g + 1))
  have hfin : ((Set.univ : Set (w613553 g)).pi fun _ =>
      (Set.univ : Set (w613553 g)).pi fun _ => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : w467740 g => (γ.1 : w613553 g → w613553 g → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro γ hγ i _ j _
  have h := (key γ hγ i j).trans hN
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast h

end w810138
