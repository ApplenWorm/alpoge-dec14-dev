module

public import P.M03453
public import P.M49854

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w406946

open w883580 w357961 w920300.v477383

theorem w724295 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    (ξ : w889322 w (∀ α, ZMod (Q α))) (y : w889322 w (∀ α, ZMod (q α))) : Le w961946 ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => w961946 (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

theorem w568043 {r : ℕ} {k₀ k₁ : ℤ} {ω P : w189047} (hr : 1 ≤ r) (hP : P.v364617 r k₀ k₁)
    (hs : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ P j k) :
    ω.v364617 r k₀ k₁ := by
  obtain ⟨_, h1, h2, h3⟩ := hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => (hle j k).trans (h1 j k),
    fun j k hj => le_antisymm ((hle j k).trans (h2 j k hj).le) (by positivity), fun j k w713276 => h3 j k ?_⟩
  · have h := hs j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have key : ((ω (j + 1) k : ℝ≥0) : ℝ) ≤ ω j k := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (by linarith : (0 : ℝ) < r) (sub_pos.mpr hlt)]
    exact_mod_cast key
  · intro hz
    apply w713276
    exact le_antisymm (hz ▸ hle j k) (by positivity)

theorem w622097 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R o o' : ℝ} (h : w790130 y R o)
    (ho : o ≤ o') : w790130 y R o' := fun X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans ho⟩

theorem w345579 {sc : w816080} (hT : 1 ≤ sc.T) {k k' : ℕ} (hk : k ≤ k') : w648824.v670591 sc k ≤ w648824.v670591 sc k' := by
  unfold w648824.v670591
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 / 3 : ℝ)) ^ k' ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem w279591 {sc : w816080} (hT : 1 ≤ sc.T) : sc.T⁻¹ ≤ w648824.v670591 sc 7 := by
  unfold w648824.v670591
  rw [← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hT
  norm_num

theorem w318528 {c : ℕ} {Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U w683295 US zc δ δ₁ o e Λ : ℝ}
    (hR : w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ) :
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 :=
  ⟨hR.env, hR.w776342, hR.w687568, hR.w419725, hR.w146718, hR.r_le, hR.w746093, hR.w241194, hR.w546014,
    hR.w211571, hR.w716809, hR.w883062, hR.w107826, hR.w898879, hR.card_le, hR.w788589, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩


theorem w871798 {s δ e1 w574061 w727708 w586233 κ u v w487020 w949345 o w480636 w042389 C1 : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (he1 : 0 ≤ e1) (w689903 : e1 ≤ w586233) (w337467 : 0 ≤ w574061) (w500841 : w574061 ≤ w586233) (w439291 : 0 ≤ w727708) (w277240 : w727708 ≤ w586233)
    (hκ : κ ≤ 2 * w586233) (hu : u ≤ w586233) (w961853 : 0 ≤ v) (w573381 : v ≤ w586233) (w872672 : 0 ≤ w487020) (hrx : 0 ≤ w949345) (ho : 0 ≤ o)
    (hδr : 0 ≤ w480636) (w821773 : 0 ≤ C1) :
    δ * s + e1 * s + 8 * κ + w574061 + 20 * (w727708 + C1 * (w949345 * o + w480636)) + u
        + 2 * ((w042389 * w586233 + w042389 * w487020) * s + w042389 * w586233 + w042389 * v) ≤
      (δ + (100 + 10 * |w042389| + 20 * C1) * w586233 + (100 + 10 * |w042389| + 20 * C1) * w487020
        + (100 + 10 * |w042389| + 20 * C1) * w949345 * o + (100 + 10 * |w042389| + 20 * C1) * w480636 - 2 * e1) * s := by
  have hs0 : 0 ≤ s := by linarith
  have w726358 : 0 ≤ w586233 := he1.trans w689903
  have hA := abs_nonneg w042389
  have w353937 := le_abs_self w042389
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ x * s := fun x hx => le_mul_of_one_le_right hx hs
  have f1 : w042389 * w586233 * s ≤ |w042389| * w586233 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w353937 w726358) hs0
  have f2 : w042389 * w487020 * s ≤ |w042389| * w487020 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w353937 w872672) hs0
  have w207706 : w042389 * w586233 ≤ |w042389| * w586233 * s :=
    (mul_le_mul_of_nonneg_right w353937 w726358).trans (up _ (mul_nonneg hA w726358))
  have w816711 : w042389 * v ≤ |w042389| * w586233 * s :=
    ((mul_le_mul_of_nonneg_right w353937 w961853).trans (mul_le_mul_of_nonneg_left w573381 hA)).trans (up _ (mul_nonneg hA w726358))
  have w337210 : w586233 ≤ w586233 * s := up _ w726358
  have w182488 : C1 * w949345 * o ≤ C1 * w949345 * o * s := up _ (mul_nonneg (mul_nonneg w821773 hrx) ho)
  have w544219 : C1 * w480636 ≤ C1 * w480636 * s := up _ (mul_nonneg w821773 hδr)
  have w075745 : e1 * s ≤ w586233 * s := mul_le_mul_of_nonneg_right w689903 hs0
  have g1 : 0 ≤ C1 * w586233 * s := mul_nonneg (mul_nonneg w821773 w726358) hs0
  have g2 : 0 ≤ |w042389| * w586233 * s := mul_nonneg (mul_nonneg hA w726358) hs0
  have w731638 : 0 ≤ w487020 * s := mul_nonneg w872672 hs0
  have w969539 : 0 ≤ |w042389| * w487020 * s := mul_nonneg (mul_nonneg hA w872672) hs0
  have w120277 : 0 ≤ C1 * w487020 * s := mul_nonneg (mul_nonneg w821773 w872672) hs0
  have w393090 : 0 ≤ w949345 * o * s := mul_nonneg (mul_nonneg hrx ho) hs0
  have w002667 : 0 ≤ |w042389| * w949345 * o * s := mul_nonneg (mul_nonneg (mul_nonneg hA hrx) ho) hs0
  have w817409 : 0 ≤ w480636 * s := mul_nonneg hδr hs0
  have w029795 : 0 ≤ |w042389| * w480636 * s := mul_nonneg (mul_nonneg hA hδr) hs0
  have w762454 : 0 ≤ w586233 * s := mul_nonneg w726358 hs0
  nlinarith only [f1, f2, w207706, w816711, w337210, w182488, w544219, w075745, g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795, w762454, w500841, w277240, hκ, hu, hδ]

end w920300.v468098.w406946
