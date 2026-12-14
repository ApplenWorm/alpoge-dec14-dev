import P.M13139
import P.M05083

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w175273.w915989
open w581521 w581521.w234091 w581521.w234091.v747052 w581521.L w581521.w063846 Matrix Module
open w810138 (w478944 w300491)
open w810138.F (v089376)
variable {D D' E : w063846} {σ : ℂ ≃+* ℂ} {T : w494702 D} {T' : w494702 D'} {P : w494702 E}
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem _root_.w740358.w443035 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (y : w281848) (S : w911996) : w740358.w074711 w568087 S := by
  refine fun g => w056784.w054713.mono (lb.good g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 w894543 B => ?_
  obtain ⟨w925231, al⟩ := (S.C B.D).base M M0 w894543
  obtain ⟨w183258, z0, w085608⟩ := v418731 (w228282.w556295.1 (w228282.w005768 M0)) al
  obtain ⟨ζ, z, f⟩ := v418731 z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := w085608 σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.w094850 g r M M0 hg.w670872 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 w894543 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := w469259 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := w523322 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.v164908 h.2.1.1) (w925231.model.ne _ h.2.1.2)
    (w864450 (w203803 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, w731638, e'⟩ := (w925231.sep p c2.2.1 _ h.2.1.2).1 h2
  have w110838 : ∀ T ∈ w228282.w982834 g r, w810138.w814753 M (w228282.v918804 T) = fun k => w228282.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have w731930 : w228282.v918804 w = w228282.v918804 T := by
    rw [(((a.l.w556812 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [w228282.v918804, w228282.v394629]
  obtain ⟨v, m1, w915672⟩ := w575726 a.G hg w894543 s1 (τ := w228282.v918804 x.1) (τ' := w228282.v918804 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine w864450 (y := w810138.w814753 M (w228282.v918804 T)) ?_ ?_
    · rw [w110838 _ hx.1, w110838 _ c1.2.1]; exact w399228 _ c1.2.2
    · rw [← w731930, w110838 _ g2.1, w110838 _ h.2.1.1, e]; exact w399228 _ ((((a.b.w860498 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨w879484, t1, t2⟩ := y.w606828 g _ _ _ B.w979631
  obtain ⟨u1, w066881, -⟩ := t2 σ _ _ v m1 w915672
  obtain ⟨z', w780697, w258653, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.v687841 x) (w105584 hx)
  have w743280 := ((y.m0 _ (w964141 (S.C B.D)) σ _ _ u m).2.2.1 δ (w912113 w894543 w731638)).1
  rw [← e'] at w743280
  exact v227210 y B.w938532 (P := w964141 (S.C B.E)) (y.w603763 g _ _ _ B.w979631 w879484 t1 _ _) (y.pc _ _ _ (S.C B.D)) w066881 w743280 w258653
end w175273.w915989
end
