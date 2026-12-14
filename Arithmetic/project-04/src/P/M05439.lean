import P.M65227
import P.M55803

noncomputable section

namespace w439130.w101341

open MvPolynomial V.w052580 V.w618655 v518328

def v287062 : Prop := ∃ (g : ℕ) (Y : w379801 1), Y.n = 1 ∧ v999155 (M := 1) g ![X 0 * X 1 * (X 1 - X 0)] (fun _ => 3) ![] ∧
  Y.v074912 g ∧ aeval Y.x (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
  w797244 Y ![X 0 * X 1 * (X 1 - X 0)] 3 ∧ ∀ (F : Type) [Field F] (t : F), w440010 Y.x ![1, t]

def w988212 : Prop := w824234.w945519 → v287062

end w439130.w101341
