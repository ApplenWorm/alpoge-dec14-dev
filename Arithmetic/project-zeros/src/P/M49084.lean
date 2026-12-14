module

public import P.M20465

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w599604
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

def u₀ (F : E.w168529) : E.w.W.M.F :=
  E.w158919 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def w539138 (F : E.w168529) : E.w.W.M.F := (E.A)⁻¹ • w536291 F

theorem v102015 (F : E.w168529) : F.u = E.A • u₀ F := rfl

theorem w099925 (E : w541013 L) : E.A ≠ 0 := by
  have hb : 0 < E.g.β := E.g.w751549
  have w512847 : (0 : ℝ) < E.Z := by linarith [E.w472339]
  intro h
  have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [w541013.A, NNReal.coe_zero, Real.coe_toNNReal _ (mul_pos hb w512847).le] at h'
  exact (mul_pos hb w512847).ne' h'

theorem w337902 (F : E.w168529) : E.A • (u₀ F ⊞₂ w539138 F) = F.u ⊞₂ w536291 F := by
  rw [w903466.w658576, w539138, smul_smul, mul_inv_cancel₀ (w099925 E), one_smul, v102015]

end w920300.w541013.w262893.w599604

end
