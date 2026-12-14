module
public import P.M87576
public import P.M00549
public import P.M11702
public import P.M43692
public import P.M21962

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w336993 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 F.y F.q (w876644 F j)) (E.w306712 (E.ℛ.w293067 F.v116123 F.q (w876644 F j))) := by
  intro κ k
  refine ⟨0, ?_⟩
  intro E _ F _ j
  obtain ⟨g, hg⟩ := w357961.w080701.w369767.conj F.w405995 (w309317 F j)
  have w711106 : w205776 g F.X = w876644 F j := congrArg (fun Z : w131897 → _ => fun ω => (Z ω).1) hg
  have hX : w369767 F.X := w357961.w080701.w063112.w812984 (E' := fun ω k => F.w220291 k ω) F.w405995
  have hy : w733139 E.w E.sc E.w229224 E.B F.m F.y :=
    ⟨F.w562341, F.m_le_n, E.g, E.w654594, E.w989337, w481474.w680212 (E := E) fun τ j' => by
      unfold w637528
      split_ifs
      exacts [F.w079639.trans F.r_le, Nat.zero_le _]⟩
  have hz : w733139 E.w E.sc E.w229224 E.B F.m F.v116123 :=
    ⟨F.w562341, F.m_le_n, E.g, E.w654594, E.w989337,
      w777362.w528179.w958108 E
        (fun τ j' k' => w777362.w528179.w282824 E F.r (fun _ _ k'' => F.w364546 k'') τ j' k')
        (fun τ j' k' => w777362.w528179.w221432 E F.r (fun _ _ => F.w208730) τ j' k')
        (fun τ j' k' hk => w777362.w528179.w153292 E _ (le_trans F.r_le hk) τ j')⟩
  have w445233 : E.ℛ.w293067 F.y F.q (w876644 F j) = g • F.w362432 := by
    rw [← w711106]
    exact ((E.ℛ.eqv hy F.adm) g F.X hX).symm
  have w337609 : E.ℛ.w293067 F.v116123 F.q (w876644 F j) = g • E.ℛ.w293067 F.v116123 F.q F.X := by
    rw [← w711106]
    exact ((E.ℛ.eqv hz F.adm) g F.X hX).symm
  have w167635 : ∀ u : E.w.W.M.F, E.w306712 (g • u) = g • E.w306712 u := by
    intro u
    unfold w541013.w306712
    rw [← smul_comm g E.A u]
    exact w379801.w275783 (S := E.S) g _
  rw [w445233, w337609, w167635, w379801.w115964 (S := E.S)]
  have w512847 : (0 : ℝ) ≤ E.Z ^ k := pow_nonneg (le_trans (by norm_num) E.w472339) k
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.w751549.le (inv_nonneg.mpr w512847)
  linarith

end w920300.w541013.w415458

end
