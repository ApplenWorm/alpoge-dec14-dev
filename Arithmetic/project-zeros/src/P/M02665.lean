module

public import P.M86898
public import P.M85606

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w732033
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w876666 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    (E.A : ℝ) * w530770 F.B (w392675 F 0) ≤ E.S.b F.B (E.S.v885041 (E.A • w392675 F 0)) := by
  refine ⟨0, fun E _ F => ?_⟩
  have w604799 := F.w988617
  have w123776 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have hu0 := F.X.w536483 0 (Nat.zero_le _)
  have hu1 : w369767 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    w063112.w949131 (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : w369767 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    w063112.w812984 (E' := F.X.U) hu1
  have hu3 := (w834876
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hunif : w369767 (F.X.X 0) := by simpa using hu3
  have hn : w521195 F.B := E.ℛ.w252960 (F.X.X 0) w123776 w604799.2.2.2.2 hunif
  have hB : F.B.v463997 = 0 := w289769.w363842 E.w.toExt hn
  have key := (E.S.v485645.w429547 F.B (E.A • w392675 F 0)).1
  rw [w289769.w092284 E.w.toExt hB, w659468] at key
  exact key

end w920300.w541013.w346616.w732033

end
