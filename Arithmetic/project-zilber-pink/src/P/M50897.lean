module
public import P.M01925

public section

namespace w439130.w611278

open MvPolynomial MeasureTheory

private theorem w168726 {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (hf : ∀ c, AnalyticOnNhd ℂ (f c) Set.univ)
    (Q : MvPolynomial σ L) :
    AnalyticOnNhd ℂ (fun z => eval₂ i (fun c => f c z) Q) Set.univ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq =>
    simp only [eval₂_add]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact fun z hz => (hp z hz).mul (hf n z hz)

private theorem w040895 {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem w329383 : w589034 := by
  intro hAn w025539 g M τ hτ L _ i Q hQ
  have w310887 := w168726 i (fun c z => w304546 M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have w713276 : ∃ z, eval₂ i (fun c => w304546 M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [w798904, RingHom.mem_ker]
    funext z
    rw [w040895]
    exact hcon z
  have w579418 := w025539 g _ w310887 w713276
  rw [ae_iff]
  simpa using w579418

end w439130.w611278
