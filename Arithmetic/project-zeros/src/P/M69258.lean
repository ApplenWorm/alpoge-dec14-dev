module

public import P.M83083
public import P.M40657

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w595988.w904450
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v479243 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
    ∀ u' : E.w.W.M.F, v690086.w950391 E.w.tov166225 u' → w560912.w880964 (w851296 E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, v050344 F.X.V y → w560912.w746031 (w851296 E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, w521195 y → v050344 F.X.w110366 y → w560912.w746031 (w851296 E.w.W F.X.V) u' y) →
      E.S.b (F.w017481 ⊞₂ w851296 E.w.W F.X.V) (E.S.v885041 F.w391006) + E.S.b u' (E.S.v885041 F.w391006) ≤
        E.S.b F.w017481 (E.S.v885041 F.w391006) + E.g.β * (E.Z ^ k)⁻¹ / 2 := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _ u' hu' hO _ w911548
  have := E.w.w175832
  have w193832 : Loc F.X.V := F.X.w405995.1.comp (fun t => t.2.1)
  have w737560 : v690086.w950391 E.w.tov166225 (w851296 E.w.W F.X.V) := ⟨_, w437213 w193832, rfl⟩
  have w778725 : w369767 F.X.w110366 := w063112.w812984 F.X.w405995
  have w363919 := F.w687428
  have w577631 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨w363919.1, w363919.2.1, E.g, E.w654594, E.w989337, w363919.2.2.2.1⟩
  have w020163 : w521195 F.w017481 := E.ℛ.w252960 F.X.w110366 w577631 w363919.2.2.2.2 w778725
  have w686217 : v050344 F.X.w110366 F.w017481 := E.ℛ.fix F.X.w110366 w577631 w363919.2.2.2.2 w778725
  have w892758 : w560912.w746031 (w851296 E.w.W F.X.V) u' F.w017481 := w911548 _ w020163 w686217
  have w431140 : w560912.w746031 (w851296 E.w.W F.X.V) u' (w851296 E.w.W F.X.V) := hO.w472739
  have w026327 : w560912.w746031 u' (w851296 E.w.W F.X.V) (F.w017481 ⊞₂ w851296 E.w.W F.X.V) := (hO.w867545 w892758 w431140).symm
  have w850081 : (F.w017481 ⊞₂ w851296 E.w.W F.X.V).v463997 = 0 := by
    rw [w560912.w115079, w020163.v463997, (w386961 w193832).v463997, add_zero]
  have hvol : E.S.w907786 (E.S.v885041 F.w391006) = 0 := (E.S.v485645.w453492 F.w391006 F.w391006).2.1
  have hs := w379801.w617721 E.S hu' w737560 hO.symm w026327 w850081 _ hvol
  rw [hO.w527326 w892758] at hs
  have w512847 : 0 < E.Z := by linarith [E.w472339]
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    have := E.g.w751549
    positivity
  linarith

end w920300.w541013.w595988.w904450

end
