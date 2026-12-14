module
public import P.M25131
public import P.M72080

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961
namespace w472536

theorem w660836 {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.v229830 X) (hY : T.v229830 Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ v747052.Sub.v663963 t ⊥ ≤ Y ⊔ T.w857491 q X) :
    ENNReal.ofReal (q * (T.v857391 X - T.v857391 Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [w924590.w729207 T.tow924590 t hYX]
  refine le_trans ?_ (w924590.w895721 T.tow924590 X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.v857391 X) ≤ T.rel X (Y ⊔ T.w857491 q X) + ENNReal.ofReal (q * T.v857391 Y) := by
    rw [← w645948.w382817 hX hYX hq, ← T.tow924590.w961613 Y (T.w857491 q (T.o.pow ι)), hY.2.2 q hq, hY.w530617 hq]
  have hrk : 0 ≤ q * T.v857391 Y := mul_nonneg hq (by unfold v556251.v857391; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel


theorem w531564 {A : v746865} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S' : A.M.Sub ι}
    (K : A.M.Sub ι') (w962639 : S ≤ S') (w102701 : v746865.w373349 ev S = v746865.w373349 ev S')
    (w441061 : v746865.v569334 ev S' = v746865.w373349 (l - u • l') K) (hl : v746865.w373349 l K ≤ S) (hl' : v746865.w373349 l' K ≤ S') :
    A.w546686 ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (w322504.w553964 S' - w322504.w553964 S) ≤ A.w546686 ℓ ev S := by
  have hX := A.w087250 ℓ S'
  have hY := A.w087250 ℓ S
  have hK0 := (A.w087250 ℓ K).1
  have hYX : A.w199037 ℓ S ≤ A.w199037 ℓ S' := (A.w199037 ℓ).monotone w962639
  have w051119 : A.w199037 ℓ S' ⊓ v747052.Sub.v663963 ev ⊥ = (A.w199037 ℓ K).map (l - u • l') := by
    rw [← v746865.w178566, w441061, v746865.w104988 ℓ hs]
  have h1 : (A.w199037 ℓ K).map l ≤ A.w199037 ℓ S := (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone hl)
  have h2 : (A.w199037 ℓ K).map l' ≤ A.w199037 ℓ S' := (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone hl')
  have w221389 : (A.w199037 ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.w944867 _ _ hK0.1
  have hu0 : -u ≠ 0 := neg_ne_zero.2 hu
  have w107972 : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have h2' : (A.w199037 ℓ K).map ((-u) • l') ≤ (A.pl ℓ).T.w857491 (padicValInt ℓ u) (A.w199037 ℓ S') := by
    have w387345 : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [w387345, ← v747052.Sub.v708928, A.w282760 ℓ _ w221389 _ hu0, w107972]
    exact (v556251.w369498 _ w221389 hX.1.1).2 h2
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hK : A.w199037 ℓ S' ⊓ v747052.Sub.v663963 ev ⊥ ≤ A.w199037 ℓ S ⊔ (A.pl ℓ).T.w857491 (padicValInt ℓ u) (A.w199037 ℓ S') := by
    rw [w051119, hsplit]
    exact (w645948.v047842 _ _ _).trans (sup_le_sup h1 h2')
  have w137697 := w660836 hX.1 hY.1 hYX ev (Nat.cast_nonneg _) hK
  rw [hX.2, hY.2] at w137697
  have hB : (A.w199037 ℓ S').map ev ≤ A.w199037 ℓ (S.map (w837720 ℚ ev)) := by
    have := A.w536965 ℓ ev S'
    have e : S.map (w837720 ℚ ev) = S'.map (w837720 ℚ ev) := w102701
    rw [e]; exact this
  have hm : (A.w199037 ℓ S).map ev ≤ (A.w199037 ℓ S').map ev := v747052.Sub.v146988 ev hYX
  unfold v746865.w546686
  have hS : S'.map (w837720 ℚ ev) = S.map (w837720 ℚ ev) := w102701.symm
  rw [hS]
  have hch := w924590.w911570 (A.pl ℓ).T.tow924590 (hm.trans hB) ((A.w199037 ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (w322504.w553964 S' - w322504.w553964 S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (w322504.w553964 S' - w322504.w553964 S) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hq]
  exact add_le_add_right w137697 _

end w472536
end w883580.Field
