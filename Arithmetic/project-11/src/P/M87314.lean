import P.M04338
import P.M83428
import P.M67174

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655

private theorem w057581 {a : ℕ} {G G' : ℕ → ℕ} (hG : v155653 a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, w350180⟩, w571671⟩ := hG
  have w570746 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (w350180 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (w570746 b)
  have w175063 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have w724196 : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := w724196
    _ ≤ G g := w570746 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := w175063
    _ ≤ G' g := w571671 g

theorem w627152.w498749 : w426908 w003258.w221508 := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨w957938.w257417 𝓜,
    (w003258.w662657 hB).trans (w057581 hG g),
    w003258.w500194 w957938.w376598 𝓜 I hH hC⟩

end w403962.w820376.w057328
