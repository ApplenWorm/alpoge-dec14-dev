module
public import P.M52913
public import P.M69642
public import P.M50779
public import P.M69789
public import P.M07785
public import P.M21322
public import P.M87874

@[expose] public section

open Polynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w904492

theorem w900359 {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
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

theorem w988769 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (p : ℤ × ℤ) (d : ℕ) :
    w271316 p.2 (-p.1) d = (p.2 * g 1 1 + p.1 * g 1 0) • w271316 (g 0 0) (g 0 1) d +
      (-(g 0 0 * p.1 + g 0 1 * p.2)) • w271316 (g 1 0) (g 1 1) d := by
  rw [Matrix.det_fin_two] at hg
  have e1 : p.2 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 0 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 0 := by
    linear_combination (-p.2) * hg
  have e2 : -p.1 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 1 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 1 := by
    linear_combination p.1 * hg
  ext i j
  simp only [w271316, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · omega
  · linear_combination e1
  · linear_combination e2
  · ring

theorem w653189 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.w932892 (v385319 p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) :
    ENNReal.ofReal (padicValInt ℓ (E.u v p) * (w322504.w553964 (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)) -
        w322504.w553964 (w111032 E.tov999155 (d + 1) m (d + 1)))) ≤
      (A.pl ℓ).T.rel ((A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))).map (w781849 p (d + 1)))
        ((A.w199037 ℓ (w111032 E.tov999155 (d + 1) m (d + 1))).map (w781849 p (d + 1))) := by
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  have w325487 : E.tov999155.w932892 (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hoff.1 ?_, fun w h => hoff.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      show ((p.1 : ℚ), (p.2 : ℚ)) = 0
      rw [h1, h2]
      rfl
    · simp only [w904492.v999155.v957874, v385319] at h ⊢
      linear_combination -h
  have hBc : (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)).v663963 (w271316 (p.2 : ℚ) (-(p.1 : ℚ)) d) =
      w111032 E.tov999155 (d + 1) (v ::ₘ m) d :=
    w238291 E.tov999155 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ)) w325487 hcard
  have w441061 : v746865.v569334 (w781849 p (d + 1)) (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)) =
      v746865.w373349 (w271316 p.2 (-p.1) d) (w111032 E.tov999155 (d + 1) (v ::ₘ m) d) := by
    simp only [v746865.v569334, v746865.w373349]
    rw [w668174.w110156, w599708 hoff.1 d, w668174.w038242, Int.cast_neg, ← hBc,
      v747052.Sub.v116500, inf_comm]
    rfl
  obtain ⟨s, hs⟩ := w668174.w143628 hp.symm.neg_right d
  have w051119 : A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)) ⊓ v747052.Sub.v663963 (w781849 p (d + 1)) ⊥ =
      (A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) d)).map (w271316 p.2 (-p.1) d) := by
    rw [← v746865.w178566, w441061, v746865.w104988 ℓ hs]
  have w923212 : w271316 p.2 (-p.1) d = (p.2 * E.w858857 v 1 1 + p.1 * E.w858857 v 1 0) • w271316 (E.w858857 v 0 0) (E.w858857 v 0 1) d +
      (-E.u v p) • w271316 (E.w858857 v 1 0) (E.w858857 v 1 1) d := w988769 (E.one v) p d
  have w790301 := (A.w087250 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) d)).1
  have hX := A.w087250 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))
  have hY := A.w087250 ℓ (w111032 E.tov999155 (d + 1) m (d + 1))
  have h1 : (A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) d)).map (w271316 (E.w858857 v 0 0) (E.w858857 v 0 1) d) ≤
      A.w199037 ℓ (w111032 E.tov999155 (d + 1) m (d + 1)) := by
    refine (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone ?_)
    have w614099 : ((E.w858857 v 0 0 : ℤ) : ℚ) = E.tov999155.g v 0 0 := by rw [E.cast v]; rfl
    have w704676 : ((E.w858857 v 0 1 : ℤ) : ℚ) = E.tov999155.g v 0 1 := by rw [E.cast v]; rfl
    rw [w668174.w038242, w839415 E.tov999155 (d + 1) v m d, w614099, w704676]
    exact v747052.Sub.v142627 _ _
  have h2 : (A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) d)).map (w271316 (E.w858857 v 1 0) (E.w858857 v 1 1) d) ≤
      A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)) := by
    refine (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone ?_)
    rw [w668174.w038242]
    exact w493559 E.tov999155 hcard _ _
  have w221389 : (A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) d)).map (w271316 (E.w858857 v 1 0) (E.w858857 v 1 1) d) ∈
      (A.pl ℓ).T.C (Fin (d + 1)) := (A.pl ℓ).T.w944867 _ _ w790301.1
  have hu0 : -E.u v p ≠ 0 := neg_ne_zero.2 (w668174.w746958 E hoff v)
  have w107972 : padicValInt ℓ (-E.u v p) = padicValInt ℓ (E.u v p) := by simp [padicValInt]
  have h2' : (A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) d)).map
        ((-E.u v p) • w271316 (E.w858857 v 1 0) (E.w858857 v 1 1) d) ≤
      (A.pl ℓ).T.w857491 (padicValInt ℓ (E.u v p)) (A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))) := by
    have w387345 : (-E.u v p) • w271316 (E.w858857 v 1 0) (E.w858857 v 1 1) d =
        ((-E.u v p) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) * w271316 (E.w858857 v 1 0) (E.w858857 v 1 1) d := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [w387345, ← v747052.Sub.v708928, A.w282760 ℓ _ w221389 _ hu0, w107972]
    exact (v556251.w369498 _ w221389 hX.1.1).2 h2
  have hK : A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)) ⊓ v747052.Sub.v663963 (w781849 p (d + 1)) ⊥ ≤
      A.w199037 ℓ (w111032 E.tov999155 (d + 1) m (d + 1)) ⊔
        (A.pl ℓ).T.w857491 (padicValInt ℓ (E.u v p)) (A.w199037 ℓ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))) := by
    rw [w051119, w923212]
    exact (w645948.v047842 _ _ _).trans (sup_le_sup ((v747052.Sub.w605169 _ _ _).trans h1) h2')
  have w137697 := w900359 hX.1 hY.1
    ((A.w199037 ℓ).monotone (w294547 E.tov999155 (by omega) v)) (w781849 p (d + 1)) (Nat.cast_nonneg _) hK
  rwa [hX.2, hY.2] at w137697

end w883580
