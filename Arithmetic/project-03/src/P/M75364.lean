import P.M98170
import P.M46552


noncomputable section

namespace w439130.w611278

open Matrix w960567

theorem w925037 (g : ℕ) : 0 < w234762 g := by
  unfold w234762 w620392 w269652
  exact lt_min (by positivity) (by norm_num)

theorem w146943 (g : ℕ) : w234762 g ≤ 1 / 2 :=
  min_le_right _ _

theorem w168990 (h : w563962) :
    w256296 :=
  fun g M hM => h g _ (w925037 g) M hM

theorem w742086 (hS : w560273)
    (hE : w177321) : w456321 :=
  hE hS

theorem w549397 (hS : w560273)
    (hE : w177321) :
    ∀ g : ℕ, 0 < 4 ∧ w302767 g 2 4 :=
  fun g => ⟨by norm_num, hE hS g 2 le_rfl⟩

theorem w535558 (hL : w147327)
    (hV : w249077) (hQ : w397195)
    (hN : w248994) (hInj : w680413)
    (hnz : w252866) : w362465 := by
  have w362824 := hL hInj hnz
  have hV4 := hV w897104 w212822
    w211002 w637812
    w810078 w219484
  have w943554 := hQ w897104 hV4
  intro g M hM w157548 γ hγ hcong τ hτ A h hθ
  obtain ⟨hunit, rfl⟩ :=
    w362824 g M hM (dvd_trans (by norm_num : (6 : ℕ) ∣ 12) w157548) γ hγ hcong τ hτ A h hθ
  have h0 := hN w362824 w943554 g M hM w157548 γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

theorem w290270 (hL : w147327)
    (hV : w249077) (hQ : w397195)
    (hN : w248994) (hInj : w680413)
    (hnz : w252866) : ∀ g : ℕ, 0 < 12 ∧ w277538 g 12 :=
  fun g => ⟨by norm_num, w535558 hL hV hQ hN hInj hnz g⟩

theorem w947743 (h4 : w457301) (hP : w239475)
    (hD : w683930) (hc : w390455) (hχ : w869123)
    (hF : w879573) (w512847 : w935223)
    (hX : w229295) (w513829 : w745743)
    (hS : w011579) (hb : w927255) (hPL : w215417) :
    w168647 :=
  ⟨w512847 h4 hD hc, hX h4 hc hχ, w513829 h4 hc hF, hS, hb,
    hPL h4 hP (w512847 h4 hD hc) (hX h4 hc hχ) (w513829 h4 hc hF)⟩

end w439130.w611278

