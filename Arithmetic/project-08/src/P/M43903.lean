module
public import P.M72369
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750
open w351061 NumberField MvPolynomial Module w439130.V.w618655 w439130.V.w618655.Field

private theorem w324144 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

private theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (he : e ≤ e') (hr : r ≤ r') (h : w439130.V.w739731 e r t) : w439130.V.w739731 e' r' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hr, hz⟩

namespace w289150
variable (X : w289150)

private theorem w666759 {g g₁ : ℕ} (h : g ≤ g₁) (hX : X.v074912 g) : X.v074912 g₁ := by
  obtain ⟨hi, hb, ht, hc, ⟨h1, h2, h3⟩⟩ := hX
  exact ⟨hi, hb, ht, hc.trans h, fun j => w968506 h (h1 j), fun l => w968506 h (h2 l),
    fun i => w968506 h (h3 i)⟩

private theorem w582527 {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (w513829 : 0 ≤ J) (hX : X.w639170 g J) : X.w639170 g₁ J := by
  have hm : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) w513829
  exact ⟨fun l => (hX.1 l).trans hm, fun i => (hX.2 i).trans hm⟩

private theorem w121881 {N N₁ : ℕ} {J : ℝ} (h : N₁ ≤ N) (hX : X.v665907 N J) : X.v665907 N₁ J := by
  refine ⟨(Nat.cast_le.mpr h).trans hX.1, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (w324144 _)).trans (hX.2 k)

private theorem w420007 {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (hX : X.w069332 e r) : X.w069332 e' r' :=
  hX.imp (w211533 he) (w652693 he hr)

end w289150

theorem w290037 : w625587 := by
  intro G G' X g g₁ k J hG hg hg₁ hG' ⟨hsize, w070983, g', hg', w472424, w358325⟩
  have w513829 : 0 ≤ J := (Nat.cast_nonneg _).trans w472424.1
  have h₁ : g₁ ≤ G^[k] g' := hg₁.trans (hG.w324033 le_rfl hg')
  have h₂ : G (g' + g₁) ≤ G' g' := by
    have hs : g' + g₁ ≤ G^[k + 1] g' := hG.v707039 (hG.w016201 k g') h₁
    exact ((hG.v073861 hs).trans (hG.w324033 (by omega) le_rfl)).trans (hG' g' hg')
  have h₃ : G g₁ ≤ G' g :=
    ((hG.v073861 hg₁).trans (hG.w324033 (by omega) le_rfl)).trans (hG' g le_rfl)
  have h₄ : J / ((g' + g₁ : ℕ) + 1 : ℝ) ≤ J / (g' + 1 : ℝ) :=
    div_le_div_of_nonneg_left w513829 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)])
  refine ⟨X.w666759 hg hsize, X.w582527 hg w513829 w070983, g' + g₁, by omega, X.w121881 h₂ w472424,
    fun hx => w358325 (X.w420007 h₃ h₄ hx)⟩
