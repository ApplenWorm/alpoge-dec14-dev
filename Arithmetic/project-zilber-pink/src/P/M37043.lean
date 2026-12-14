module
public import P.M91243
public import P.M26888
public import P.M71675
public import P.M09048
public import P.M93504
public import P.M17762
public import P.M41407
public import P.M37892
public import P.M18485
public import P.M41858

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w977696 {Y κ' υ d A w369169 w265173 w737203 e w665457 w465045 w193074 : ℝ} (w579870 : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * w737203 + 2 * (50 * e) * (w369169 + w265173)) (hcap : Y ≤ κ' - υ + 0 + d * A + w665457 * w369169)
    (he0 : 0 ≤ e) (w654338 : w369169 + w265173 ≤ 3 * w465045 ^ 3 + w465045 ^ 2) (hP : w369169 ≤ 2 * w465045 ^ 3 + w465045 ^ 2)
    (hA : A ≤ w465045) (w671926 : 0 ≤ A) (he : 100 * e * (3 * w465045 ^ 3 + w465045 ^ 2) ≤ w193074)
    (w190211 : w665457 * (2 * w465045 ^ 3 + w465045 ^ 2) ≤ w193074) (w766976 : 0 ≤ w665457) :
    Y ≤ κ' - υ + w465045 * √(2 * w737203 + w193074) + w193074 := by
  have h1 : 2 * (50 * e) * (w369169 + w265173) ≤ 100 * e * (3 * w465045 ^ 3 + w465045 ^ 2) := by
    have := mul_le_mul_of_nonneg_left w654338 (by positivity : (0 : ℝ) ≤ 100 * e)
    linarith
  have hds : d ≤ √(2 * w737203 + w193074) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d * A ≤ w465045 * √(2 * w737203 + w193074) := by
    calc d * A ≤ √(2 * w737203 + w193074) * w465045 := mul_le_mul hds hA w671926 (Real.sqrt_nonneg _)
      _ = w465045 * √(2 * w737203 + w193074) := mul_comm _ _
  have h3 : w665457 * w369169 ≤ w193074 := le_trans (mul_le_mul_of_nonneg_left hP w766976) w190211
  linarith

theorem v569708 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478), w257478 ≤ (sc.T ^ 5)⁻¹ →
      K.w702867 w340002 a → (Fintype.card ν : ℝ) ≤ w465045 ^ 4 →
    ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun o γ => X γ o) → w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.w668408 fun α => w340002 (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w369767 (fun o => ((fun γ => X γ o), (fun α => W α o))) → w147085 p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * w340002 (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) hpos fun α => X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ w737203 υ : ℝ, 0 ≤ w737203 →
      w530770 (w.w420401 p (Λ.v749107 X)) u ≤ w530770 u (w.w420401 p (Λ.v749107 (w367733 w X pos W))) + w737203 →
      υ ≤ w530770 u (w233149 w p X pos t) →
      w530770 (w.w420401 p (Λ.v749107 X)) (w233149 w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          w465045 * √(2 * w737203 + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c₁, h₁⟩ := w198344.w882517 hH
  obtain ⟨c₂, h₂⟩ := w198344.w092136 hH
  obtain ⟨c₃, h₃⟩ := w198344.w749488 (L := L)
  refine ⟨max 1000 (max c₁ (max c₂ c₃)), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ w585771 w112801 hν X hX hΦ pos hinj hpos ω _ W w300802 w775671
    w732723 u hu t ht w737203 υ w868186 w003997 w202142
  have hG : w198344.w896872 K w340002 a Λ X pos ω W := ⟨w585771, w112801, hν, hX, hΦ, hinj, w300802, w775671, w732723⟩
  obtain ⟨k, w554734, w628812, hk, w074345, hBX, w739831, w063057, w617189⟩ := w198344.w617210 hG
  obtain ⟨w726112, w505548, hdy, w026327, w793224, w567796⟩ :=
    h₁ c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 hk w074345 hBX w739831 w063057 w617189
  obtain ⟨huF, w411317, hdu, huX, w682161, w916552⟩ :=
    h₂ c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG k w554734 w628812 hk w074345 hBX w739831 w063057 w617189 hpos u hu
  obtain ⟨hFn, han, he, w472331⟩ :=
    h₃ c (by omega) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X pos ω W hG w628812 w739831 t ht
  obtain ⟨w295084, w841399, C, w906346, hC, hκ, w590433, w162705, w780940, hFa⟩ := w198344.w994902 hG hk w074345 hBX w739831 w063057 w617189 t ht
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F => k • z) := isometry_smul _ k
  have w046396 : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' => by
    simp only [w058570.v050755]; exact w058570.w648701 _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [w058570.v050755]; exact w058570.w396783 _ k
  have w992796 := w198344.w130377 (w.A.res p.1.P) w628812
  have w723406 := w198344.w130377 (w.A.res p.1.P) w554734
  have w737560 : w560912.w746031 (w628812.top (w.A.res p.1.P)) (w628812.v480196 (w.A.res p.1.P)) 0 := by
    rw [w992796.w584887]; simp
  have w202913 : w560912.w880964 (0 : (w.A.res p.1.P).M.F) 0 := by unfold w560912.w880964; simp
  have w550944 : w530770 (w.w420401 p (Λ.v749107 X)) u ≤ w530770 u (k • w.w420401 p (Λ.v749107 X)) + w737203 := by rw [w026327]; exact w003997
  have hdist := w993584.w616284 (fun z => k • z) hg w046396 h0 w992796 w726112 huF w295084 w505548 w411317 hdy hdu w550944
  have w403242 := w198344.w379002 _ w554734 (w198344.w379002 _ w554734 w793224 huX) w162705
  have hC' : w841399 ⊞₂ C = 0 ⊞₂ w628812.top (w.A.res p.1.P) := by rw [w305512]; exact hC
  have hcap := w993584.w114844 (fun z => k • z) hg w046396 h0 (H := 0) (υ := υ) w992796 w726112 huF w295084 w723406 w403242 w590433
    w780940 hC' w737560 w202913 hFa (w567796 C w906346) (w682161 C w906346) (by simp) (by simp) w505548.le w411317.le hκ (by simp) w202142
  have w533739 : (0 : ℝ) ≤ w465045 := by linarith [K.w509209]
  have w722886 : w225675 (w.w420401 p (Λ.v749107 X)) ≤ w465045 ^ 3 := by
    rw [(w.w194888 p (Λ.v749107 X)).2]
    have w918091 : 0 ≤ w225675 (Λ.v749107 X) := by simp [w225675]
    exact (pow_le_pow_iff_left₀ w918091 (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have nb : ∀ x y : (w.A.res p.1.P).M.F, w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := fun x y => by
    have h := dist_triangle (x ⊞₂ y) x 0
    rw [dist_comm (x ⊞₂ y) x, w809199] at h
    have e1 : w225675 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
    have e2 : w225675 x = dist x 0 := rfl
    linarith
  have hP1 := nb (w.w420401 p (Λ.v749107 X) ⊞₂ u) (w628812.top (w.A.res p.1.P))
  have hP2 := nb (w.w420401 p (Λ.v749107 X)) u
  have he0 : 0 ≤ sc.e := by linarith [dist_nonneg.trans hdy]
  have w766976 : 0 ≤ (Fintype.card κ : ℝ) * (2 * w176568 (sc.τ / 4) sc.T) := by unfold w176568; positivity
  have w726724 : 0 ≤ w225675 u := by simp [w225675]
  exact w977696 dist_nonneg hdist hcap he0 (by nlinarith) (by nlinarith) han (by simp [w225675]) he w472331 w766976

end w883580.Field.v690086.w993584
