module

public import P.M44762
public import P.M80661
import P.M01645
import P.M36749

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985.w690541
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w891387 (hW : w883580.w356041) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w883580.w849085 n (a α))
    (t : ℝ≥0) {Z : w131897 → σ → ZMod (p ^ n)} (w512847 : w369767 Z) :
    w521195 (w883580.Cone.v896483 S n a Z ⊞₂ t • w851296 W Z) := by
  have hx : w521195 (w883580.Cone.v896483 S n a Z) := (w883580.Cone.w339247 S ha).2 Z w512847
  have hf : v050344 Z (w883580.Cone.v896483 S n a Z) := w883580.Cone.w320221 S ha w512847
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.v720974, w360789]
    exact hx
  · have hd := w703576.w335514 (W := W) w512847 ⟨hx.smul t⁻¹, (w140289 Z).1.smul t⁻¹ _ hf⟩
    have h := hd.box.smul t
    rwa [w658576, smul_smul, mul_inv_cancel₀ ht, one_smul] at h

end w920300.v795985.w690541
