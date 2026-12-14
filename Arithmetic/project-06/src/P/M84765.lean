module
public import P.M13269

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Fintype (card)

theorem w676794 (frame : w399214) (types : w430341) (w208618 : w975392)
    (w740714 : w214474) (push : w873870) (w849280 : w493032) : w144575 := by
  intro w865362 w149487 w249036 w484707 dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha w845670
    w523915 hbasis w225853 hind w169087
  obtain ⟨hs, w073567, w262360, hX, m, w285666, w917346⟩ := w845670
  obtain ⟨h1, h2, h3, h4, h5⟩ := w849280 a L m X J ha w073567 hX w285666
  have w513829 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) w285666
  have ready : 𝒢.w131981 a X L 2 :=
    ((((w249036 ℚ 𝒢 a X L).2.2.2.2.2.2 (w353121 a 9 * L) J ⟨hs, w073567, w262360, hX, m, w285666, w917346⟩).2
      a L (w353121 a 9 * L) hs w073567 w262360).2.1 2) (by omega)
  obtain ⟨I, P, hI, w557112, w559697, hP⟩ :=
    frame w249036 w484707 dependent 𝒢 a X L ι κ β f v u ready w523915.1 hbasis w225853 hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) w523915.1.1
  obtain ⟨H, w152520, w375113, w602727⟩ := w208618 w865362 w149487 types a X (L + w353121 a 2)
    (2 * (m + 1) * size (One.w289288 (2 * a + 1) a (L + w353121 a 2) + w353121 a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.w581994 u f) I P ha h3 w523915.1.1 hX w513829 (fun l => (w523915.1.2 l).2)
    w523915.2 hI w557112 hP h4 w169087
  obtain ⟨p, hp0, w513822, w398643⟩ := push w249036 w740714 𝒢 a X L
    (One.w289288 (2 * a + 1) a (L + w353121 a 2)) (w353121 a 9 * L) m J β (f ∘ I) H hs hβ w073567
    (by omega) h1 hX (fun b => (w523915.1.2 (I b)).1) w559697 w152520 w375113 w602727 h5
  exact w917346 p hp0 w513822 w398643

end w439130.V.w121505
