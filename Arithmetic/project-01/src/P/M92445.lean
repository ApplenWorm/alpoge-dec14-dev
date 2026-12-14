import P.M53664
import P.M62027
import P.M82492
import P.M42693
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

namespace w436027
variable {S : w911996 w687479} {Ω : Type} [Field Ω] [Algebra w687479 Ω] (T : w436027 S Ω)
end w436027

structure v298554 (S : w911996 w687479) (x : S.ι → w687479) (σ : w816080) (Ω : Type) [Field Ω] [Algebra w687479 Ω] extends w436027 S Ω where
  n : σ.I → ℕ
  cmp : σ.w478512 S.d n
  e : σ.w300491 Ω
  mem : ∀ u i, w u i ∈ e.O
  val : ∀ u i, e.val (w u i) = σ.w059429 S x (fun j => n j - u) i
  faithful : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.w059429 S x n) P = 0 → aeval (w 0) P = 0
  small : ∀ z ∈ Z, σ.v721114 (e.val z)

end
end w955610
