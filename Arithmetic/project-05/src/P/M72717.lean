import P.M37230

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F

namespace w831775

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem w887728 (hA : w574053) (hS : w151706) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (w381272 j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem w294625 (hSc : w676265) (w965514 : w056333) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (w167635 : (num - j * den) * b = den * a) :
    w708932 q (w381272 (j : 𝓞 F) G) num den = w708932 q G a b := by
  have h := w965514 F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden w167635

theorem w696712 (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end w831775

open w831775 in
theorem w983108 : w831775 := by
  intro w462405 w840653 hA hS hSc w965514 w679236 w489504 w027095 w482502 F _ _ q r G B a b hq hr hG hsq hB hcoeff hb w107972
  have w736210 : G ≠ 0 := by
    rintro rfl
    exact w107972 (by simp [w009707])
  obtain ⟨num, den, j, w167635, hden, hy, hlead, w221627, w225198, hnum, w694579, hgcd⟩ :=
    w462405 F q G B a b w736210 hG hB hcoeff hb w107972
  have hG' : (w381272 (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have w227713 := w887728 hA hS (j : 𝓞 F) G hsq
  obtain ⟨w965044, du, w080424, hΔ, hdisc, w100447⟩ :=
    w840653 F q (w381272 (j : 𝓞 F) G) _ (by omega) hG' w227713 hlead (w696712 _ q B hB) w221627
  obtain ⟨ζ, α, s, hs, w862653, w745606, w359813, hα⟩ := w679236 F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, w092354, hsplit, w998640, w169087⟩ := w027095 F r hr _ hy
  obtain ⟨w537118, tb, M₀, hM, w358853, w489871, w068071⟩ := w482502 F num den hden
  have w062432 := w489504 F q (w381272 (j : 𝓞 F) G) num den hden hy
  rw [w294625 hSc w965514 q G hG a b num den j hb hden w167635] at w062432
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, w537118, tb, M₀, w965044, du, w080424⟩, ?_⟩
  exact
    { w001141 := w167635
      w305471 := w862653
      split := hsplit
      w096180 := w358853
      w739387 := hdisc
      w330723 := hden
      w582849 := hy
      w257744 := ⟨hs, hn, hM, hΔ⟩
      w037721 := hlead
      w475112 := hG'
      coeff := w221627
      w224695 := w100447
      w390754 := w225198
      w391816 := hnum
      w269857 := w694579
      w720017 := hgcd
      w812382 := w745606
      w241354 := w359813
      w663912 := hα
      w517859 := w092354
      w893332 := w998640
      w935371 := w169087
      radical := w062432
      w115058 := w489871
      w579351 := w068071 }

end w439130.w000119
