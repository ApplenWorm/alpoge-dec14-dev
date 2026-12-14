module
public import P.M00780
public import P.M33764
public import P.M25733
public import P.M38101
public import P.M47074
public import P.M57528
public import P.M33429
import P.M16151

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

private theorem w398365 {G : ℕ → ℕ} (w864562 : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (w864562.2 b)

private theorem w764245 {G : ℕ → ℕ} (w864562 : w767388 G) (m : ℕ) : G m ≤ w618655.w742150 G m := by
  have h : m ≤ w618655.w673006 m :=
    (Nat.le_add_right m 2).trans (Nat.le_self_pow (by positivity) _)
  exact w864562.1 (h.trans ((w398365 w864562 _).trans (w398365 w864562 _)))

private theorem w390644 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

private theorem w662330 {ι R K : Type} [CommRing R] [Algebra ℤ R] [CommRing K]
    [Algebra R K] (w : ι → R) (p : MvPolynomial ι ℤ) :
    aeval (fun i => algebraMap R K (w i)) p = algebraMap R K (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w354992 {G : ℕ → ℕ} (w864562 : w767388 G) (w080602 : v074912.v602443 G) {k : Type}
    [Field k] [NumberField k] {r : ℕ} {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}
    (ω : w352902 ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    {ι : Type} [Fintype ι] (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : w991101 T w528699 x) (m : ℕ) (hm : ∀ i ∉ T, v992012 m (w528699 i)) (hcard : Fintype.card ι ≤ m)
    (w972207 : Fin (r + 1) → ι) (hxc : ∀ l, x (w972207 l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (Z : v963597 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) (I₀ : Fin Z.n → Fin ω.g)
    (w349006 : Fintype.card (Fin Z.n → Fin ω.g) ≤ w618655.w673006 m) (w407988 : MvPolynomial ι ℤ)
    (w785565 : aeval x w407988 ≠ 0) (P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ)
    (hP : ∀ I, v992012 (w618655.w673006 m) (P I))
    (hPe : ∀ I, e (Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I) *
      algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w w407988) ^ Z.n =
        algebraMap _ _ (aeval w (P I)))
    (hI₀ : Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I₀ ≠ 0) (hP₀ : aeval x (P I₀) ≠ 0)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I / Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I₀))
        (Z.ξ l))
    (w159613 : ¬ w536890 (G (w618655.w294428 G m)) fun t : T => x t) (l : Fin (r + 1)) :
    logHeight₁ (z l) ≤
      (w618655.w742150 G m + 1) * (logHeight (fun I => aeval x (P I)) + 2 * finrank ℚ F) := by
  classical
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (R := F) (RingHom.injective _)
  have w890316 := w080602.w129731
  have w531083 := w080602.dependent
  have w912555 := w080602.norm
  have w553300 := w080602.v508129
  set M := Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) with hM
  set W : ι → FractionRing (MvPowerSeries T F) := fun i => algebraMap _ _ (w i) with w591657
  have hWp := fun p : MvPolynomial ι ℤ =>
    w662330 (K := FractionRing (MvPowerSeries T F)) w p
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hD : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w w407988) ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).2 fun h => w785565 ?_
    rw [← w390644 x w hw0, h, map_zero]
  have he : Function.Injective e := e.toRingHom.injective
  set a : (Fin Z.n → Fin ω.g) → FractionRing (MvPowerSeries T F) := fun I =>
    algebraMap _ _ (aeval w (P I)) / algebraMap _ _ (aeval w (P I₀)) with w692773
  have w202642 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    exact mul_ne_zero ((map_ne_zero_iff _ he).2 hI₀) (pow_ne_zero _ hD)
  have haM : ∀ I, a I = e (M I / M I₀) := fun I => by
    simp only [w692773, ← hPe, map_div₀]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  have ha : ∀ I, w913216 (w618655.w673006 m) W (a I) := fun I =>
    ⟨P I, P I₀, hP I, hP I₀, fun h => w202642 ((hWp _).symm.trans h),
      ((congrArg (· * a I) (hWp (P I₀))).trans (mul_div_cancel₀ _ w202642)).trans (hWp (P I)).symm⟩
  let E : w198150 :=
    { K := FractionRing (MvPowerSeries T F), τ := T, y := fun t => W t,
      indep := by
        convert w018687 (T := T) (F := F) (fun t => x t) using 1
        all_goals first
          | exact Subsingleton.elim _ _
          | (funext t; simp only [w591657, w738511]) }
  have w541321 : ∀ l, w854558 (G m) E.y (W l) :=
    w553300 m ι (FractionRing (MvPowerSeries T F)) T w528699 W hcard hm (by
      convert w206165 T w528699 x hx w hw0 hw using 1
      exact Subsingleton.elim _ _)
  have w745425 : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (W (w972207 l)) := by
    let φ := e.toRingHom.toRatAlgHom
    have w428092 : (IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).map φ =
        IntermediateField.adjoin ℚ (Set.range a) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      congr 2
      funext I
      exact (haM I).symm
    have h := (halg l).ringHom_of_comp_eq
      ((IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).equivMap φ) e
      (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
    rw [w428092, w654995 l] at h
    exact h
  have hτ : Fintype.card E.τ ≤ m :=
    (Fintype.card_le_of_injective (Subtype.val : T → ι) Subtype.val_injective).trans hcard
  obtain ⟨L, A, hL, hA, hlead, hrel⟩ :=
    w737019 w864562 w890316 w531083 E W m hτ w541321 w349006 a ha (W (w972207 l)) (w541321 (w972207 l)) w745425
  have hspec := w744624 w x hw0 P (P I₀) hP₀
  have w429935 : aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A (Fin.last L)) ≠ 0 :=
    w431673 w864562 w912555 E W Subtype.val rfl a m
      (fun j => w854558.mono (w764245 w864562 m) (w541321 j))
      (fun j => w004972 w864562 w890316 E W m w541321 a ha j)
      (A (Fin.last L)) (hA _) hlead x _ hspec w159613
  have w581189 : ∑ j, aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A j) * z l ^ (j : ℕ) = 0 := by
    let R : MvPolynomial (ι ⊕ (Fin Z.n → Fin ω.g)) ℤ :=
      ∑ j, rename Sum.inr (A j) * X (Sum.inl (w972207 l)) ^ (j : ℕ)
    have h2 := hspec R (by
      simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
        Sum.elim_comp_inr]
      exact hrel)
    simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
      Sum.elim_comp_inr] at h2
    rw [← hxc]
    exact h2
  have w432456 := w299193 A hA (fun I => aeval x (P I)) I₀ hP₀ (z l) w429935 w581189
  have hh := logHeight_nonneg (fun I => aeval x (P I))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w463900 : Real.log ((L : ℝ) + 1) ≤ w618655.w742150 G m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by positivity)
    have hL' : (L : ℝ) ≤ w618655.w742150 G m := by exact_mod_cast hL
    linarith
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hS : (0 : ℝ) ≤ w618655.w742150 G m := Nat.cast_nonneg _
  have h1 : (finrank ℚ F : ℝ) * Real.log (L + 1) ≤ finrank ℚ F * w618655.w742150 G m :=
    mul_le_mul_of_nonneg_left w463900 hd
  have h2 : (w618655.w742150 G m : ℝ) * finrank ℚ F * Real.log 2 ≤ w618655.w742150 G m * finrank ℚ F :=
    mul_le_of_le_one_right (mul_nonneg hS hd) w203211
  nlinarith

end w387988.w607049.w782690
