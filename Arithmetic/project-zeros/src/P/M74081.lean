module

public import P.M26907
public import P.M21962

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w560429

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v008408 (E : w541013 L) {m q : ℕ} [NeZero q] {a Θ : w354910 L} (ha : E.w323743 m a q) (hΘ : E.w323743 m Θ q)
    (ξ : ℝ≥0) {X X' : w131897 → w778835 E.w.D q} (hX : w369767 X) (hX' : w369767 X') :
    E.S.b (E.ℛ.w293067 a q X') (E.S.v885041 (ξ • E.ℛ.w293067 Θ q X')) =
      E.S.b (E.ℛ.w293067 a q X) (E.S.v885041 (ξ • E.ℛ.w293067 Θ q X)) := by
  obtain ⟨g, hg⟩ := w357961.w080701.w369767.conj hX hX'
  subst hg
  have w050328 : ∀ {b : w354910 L}, E.w323743 m b q → w733139 E.w E.sc E.w229224 E.B m b := fun h =>
    ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  have h1 : E.ℛ.w293067 a q (w357961.w080701.w205776 g X) = g • E.ℛ.w293067 a q X :=
    ((E.ℛ.eqv (w050328 ha) ha.2.2.2.2) g X hX).symm
  have h2 : E.ℛ.w293067 Θ q (w357961.w080701.w205776 g X) = g • E.ℛ.w293067 Θ q X :=
    ((E.ℛ.eqv (w050328 hΘ) hΘ.2.2.2.2) g X hX).symm
  rw [h1, h2, ← w357961.w080701.w027568, w920300.w379801.w275783 E.S, w920300.w379801.w115964 E.S]

end w920300.w560429

end
