import P.M40062
import P.M52806

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959

section
variable {F : Type} [Field F] [NumberField F]

private theorem w324144 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w340527 (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : 0 ≤ w255201 G α β lam := by
  have hP0 : ∀ {σ : Type} (P : MvPolynomial σ F), 0 ≤ v088786 P := fun P =>
    Finset.sum_nonneg fun _ _ => w324144 _
  have w736210 : 0 ≤ v152075 G := Finset.sum_nonneg fun _ _ => hP0 _
  unfold w255201
  linarith [w324144 α, w324144 β, hP0 lam]

end

theorem w883265 : w074908 := by
  intro B hT hB a N d F _ _ _ G α β lam w196031 s t hs
  have h1 := hB a N F G α β lam w196031 s t hs
  have h2 := hT (B a N) F
  have h0 := w340527 G α β lam
  have hA : (B a N : ℝ) ≤ ((9 * B a N * (B a N).factorial : ℕ) : ℝ) := by
    have : B a N ≤ 9 * B a N * (B a N).factorial := by
      have := (B a N).factorial_pos
      nlinarith
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_right hA h0
  unfold w255201 at h1 h3
  linarith

end w439130.w906888
