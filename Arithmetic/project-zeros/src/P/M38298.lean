module
public import P.M13559
public import P.M52124

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397.w907917
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w968290 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      ∀ {m : ℕ} (C : w131897 → Fin m), w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      w704569 C (fun ω => (F.X.V ω, F.X.A ω)) →
      w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.v885041 (w321216 F)) + w530770 F.B (w883766 F C) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.v885041 (w321216 F ⊞₂ w883766 F C)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ m C hU hC w320070 => ?_⟩
  have w815496 := w883580.w639156 E.S.v485645 (w301710 F) (w651131 F) (w059364 F C (hU.1.w966344 fun ω ω' e => congrArg Prod.snd e))
  rw [w228681 F C hU hC w320070, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at w815496
  have w512847 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have hε : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.w751549.le (inv_nonneg.2 (pow_nonneg w512847.le k))
  exact le_trans (sub_le_self _ hε) w815496

end w920300.w541013.w928397.w907917

end
