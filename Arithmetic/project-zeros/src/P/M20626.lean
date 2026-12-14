module

public import P.M59447
import P.M04995

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w205903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

theorem w044136 (F : E.w168529) {k : ℕ} (hk : k < F.r) :
    w369767 fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω) := by
  have hk' : k < F.S.r := by rw [F.r_eq]; exact hk
  have hfr := F.X.w536483 k hk'.le
  have hp : w369767 (v908891 (fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω)) F.X.U) := by
    refine w719364 hfr (fun ω ω' => ?_) ?_
    · simp only [v908891, T₀, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hU⟩
        refine ⟨⟨by simpa using congrFun h2 ⟨0, by omega⟩, ⟨h1, funext fun i => congrFun h2 ⟨i + 2, by omega⟩⟩,
          congrFun h2 ⟨1, by omega⟩⟩, hU⟩
      · rintro ⟨⟨h0, ⟨h1, hh⟩, w860464⟩, hU⟩
        refine ⟨h1, funext fun i => ?_, hU⟩
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simpa using h0
        | 1, _ => exact w860464
        | i + 2, hi => exact congrFun hh ⟨i, by omega⟩
    · have e1 : (∏ x : Fin (F.S.r + 1 - k), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + (x : ℕ))))) =
          (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N k))) * (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + 1)))) *
            ∏ x : Fin (F.S.r - k - 1), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + ((x : ℕ) + 2)))) := by
        rw [show F.S.r + 1 - k = F.S.r - k - 1 + 2 by omega, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, add_zero, zero_add, Nat.reduceAdd, add_assoc]
        ring
      simp only [Fintype.card_prod, Fintype.card_pi, w772727]
      rw [e1]
      ring
  exact w063112.w812984 hp

theorem w996089 (F : E.w168529) {k : ℕ} (hk : k < F.r) : w369767 fun ω γ => w434347 F k γ ω := by
  have h2 : w369767 (v908891 (T₀ F k) (F.X.X (k + 1))) :=
    w063112.w949131 (E := F.X.X k) (w044136 F hk)
  refine w719364 h2 (fun ω ω' => ?_) ?_
  · simp only [v908891, T₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext γ
      rcases γ with (i | i) | u
      · rw [congrFun (w810351 F k i) ω, congrFun (w810351 F k i) ω']; exact congrFun ha i
      · rw [congrFun (w480525 F k i) ω, congrFun (w480525 F k i) ω']; exact congrFun hb i
      · rw [congrFun (w198746 F k) ω, congrFun (w198746 F k) ω']; exact hc
    · intro h
      refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · have := congrFun h (.inl (.inl i))
        rw [congrFun (w810351 F k i) ω, congrFun (w810351 F k i) ω'] at this
        exact this
      · have := congrFun h (.inl (.inr i))
        rw [congrFun (w480525 F k i) ω, congrFun (w480525 F k i) ω'] at this
        exact this
      · have := congrFun h (.inr ())
        rw [congrFun (w198746 F k) ω, congrFun (w198746 F k) ω'] at this
        exact this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_unique, w772727]
    rfl

end w920300.w541013.w346616.w205903

end
