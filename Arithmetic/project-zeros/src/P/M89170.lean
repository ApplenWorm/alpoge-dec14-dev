module
public import P.M91876
public import P.M48227
public import P.M92907
public import P.M87424
public import P.M07124
public import P.M30862
public import P.M65960
public import P.M44294
public import P.M02088
public import P.M49035
public import P.M69789

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

theorem w434822 {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* w637941 P} (u : O) {q e : ℕ} {w167535 : Matrix (Fin q) (Fin e) O}
    (w873243 : ∀ i j, ((P : ℕ) : O) ∣ w167535 i j -
      (tov129527 (trunc ℤ q e) * w741098 !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    w167535.map ι = w194193 (w004295 ((ι u : w637941 P) : OnePoint (w637941 P))) q e := by
  have w557112 : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).det = 1 := by
    simp [Matrix.det_fin_two]
  rw [← w014713 ι u, w372591 ι w557112 q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have w592256 : (tov129527 (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j; simp [trunc]
  rw [hadj, ← w592256]
  have hP : ι ((P : ℕ) : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero (w637941 P) (P : ℕ)
  ext i j
  simp only [Matrix.map_apply]
  obtain ⟨c, hc⟩ := w873243 i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

theorem w122517 (T : v556251) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (w820043 : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).v663963 w820043) ≤
      ∑ i : Fin q, T.rel S (U.v663963 (w996693 ℤ (fun _ : Unit => i) * w820043)) := by
  classical
  rw [v747052.Sub.v795506]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.v663963 (w996693 ℤ fun _ : Unit => i)).v663963 w820043) ≤
      ∑ i ∈ s, T.rel S (U.v663963 (w996693 ℤ (fun _ : Unit => i) * w820043)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, v747052.Sub.v726718, Finset.sum_empty]
      exact le_of_eq (T.w644840 le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, v747052.Sub.v584414, Finset.sum_insert ha, v747052.Sub.v915491]
      set w786757 := U.v663963 (w996693 ℤ (fun _ : Unit => a) * w820043) with w093696
      set w461455 := (s.inf fun i => U.v663963 (w996693 ℤ fun _ : Unit => i)).v663963 w820043 with w099323
      refine (w924590.w668624 T.tow924590 S (S ⊓ w786757) (w786757 ⊓ w461455)).trans ?_
      rw [T.w961613]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm w786757 w461455]
      exact w924590.w800780 T.tow924590 S w461455 w786757
  exact key Finset.univ

theorem w741762 (T : v556251) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (v747052.Sub.v146988 g ho).trans ?_
  rw [v747052.Sub.v186788]
  intro y hy
  rw [v747052.Sub.v501117] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [v747052.Sub.v998217] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit => g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ => by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u; exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp only [Finset.sum_apply, w830422]
  exact Finset.sum_congr rfl fun c _ => by
    exact int_smul_eq_zsmul T.mod _ _

theorem w395657 {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)} (Z : w507421 B ι R) (𝔟 : w657597 M)
    (u : O) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (w950536 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.w630965 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.v857391 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        w322504.w553964 (M := R) ((Z.w682873 𝔟 e).map (w194193 (w004295 ((ι u : w637941 P) : OnePoint (w637941 P))) q e)) := by
  classical
  obtain ⟨w167535, V, L, w960514, w833823, w873243, -⟩ := w406318 (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.w199037 (𝔟.b e) with w677583
  have hSP : B.T.v229830 S := (B.w087250 (𝔟.b e)).1
  set X := B.v847465 w167535 S with w836095
  have w189081 : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ => B.T.w455080 κ (B.T.w217317 κ)
  set U : B.T.Sub Unit := B.T.w857491 (E : ℝ) (B.T.o.pow Unit) with hU
  have w107729 : ∀ i : Fin q, B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (w996693 ℤ (fun _ : Unit => i) * V) := by
    intro i
    rw [← B.w373961, B.w560156]
    congr 1
    ext k j
    have hij := congrFun (congrFun w960514 i) j
    simp only [w066951] at hij
    simp only [w781849, one_pow, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, w996693]
    rfl
  have w167635 : ∀ i : Fin q, B.w630965 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.v857391 ∧
      B.T.rel (B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.w199037 (𝔟.v892529 (algebraMap O 𝔽 s, 1)) with w414730
    have hIP : B.T.v229830 I := (B.w087250 _).1
    have w992356 : B.T.v857391 I = 𝔟.v857391 := by
      rw [w414730, (B.w087250 _).2, 𝔟.w453610 (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.v857391 := w992356 ▸ ENNReal.toReal_nonneg
    have hY : B.v847465 (w781849 (s, 1) e) S ≤ I := by
      refine (B.w536965 (w781849 (s, 1) e) (𝔟.b e)).trans (B.w199037.monotone ?_)
      have w908846 : (toF (𝔽 := 𝔽) (w781849 (s, 1) e) : Matrix Unit (Fin e) 𝔽) = w781849 (algebraMap O 𝔽 s, 1) e := by
        rw [toF, w805920, map_one]
      rw [w908846]
      exact le_iSup (fun e => (𝔟.b e).map (w781849 (algebraMap O 𝔽 s, 1) e)) e
    have hsum := w357961.w645948.w382817 (T := B.T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [w992356] at hsum
    have w713276 : B.T.rel I (B.v847465 (w781849 (s, 1) e) S ⊔ B.T.w857491 (E : ℝ) I) +
        B.T.rel (B.v847465 (w781849 (s, 1) e) S) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 w713276
    refine ⟨?_, h2⟩
    have w227857 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at w227857
    have hle : B.w630965 𝔟 s E ≤ (B.T.rel I (B.v847465 (w781849 (s, 1) e) S ⊔ B.T.w857491 (E : ℝ) I)).toReal := by
      unfold w630965
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have w908846 : ∀ i : Fin q, B.T.rel (B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.v663963 (w996693 ℤ (fun _ : Unit => i) * V)) := by
    intro i
    rw [w107729 i, w924590.v817723 B.T.tow924590]
  set w413114 := B.T.w857491 (E : ℝ) (B.T.o.pow (Fin q)) with w332491
  set C' := B.T.w857491 ((E : ℝ) - w) (B.T.o.pow (Fin q)) with w517777
  have w109544 : U.pow (Fin q) = w413114 := by
    rw [hU, w332491, v556251.w972527, v556251.w943659 (T := B.T) _ (by simpa [v556251.w972527] using w189081 Unit)]
  have hBC : w413114 ∈ B.T.C (Fin q) := B.T.w647272 _ _ (w189081 _)
  have hXC : X ∈ B.T.C (Fin q) := B.w859572 w167535 S hSP.1
  have w512847 : X ⊓ w413114.v663963 V ≤ C' := by
    set w381933 := X ⊓ w413114.v663963 V with w508491
    have hZC : w381933 ∈ B.T.C (Fin q) := B.T.w088030 V X hXC w413114 hBC
    have w259312 : w381933.map V ≤ w413114 := v747052.Sub.w122697.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have w351557 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have w083233 : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [w083233, padicValInt.of_nat]
    have hell : v747052.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        w381933 = B.T.w857491 (w : ℝ) w381933 := by
      rw [B.w391798 w381933 hZC _ hc0, w351557]
    have w683248 : B.T.w857491 (w : ℝ) w381933 ≤ w413114 := by
      rw [← hell, ← w833823, ← v747052.Sub.v708928 L V w381933]
      refine (v747052.Sub.v146988 L w259312).trans ?_
      rw [w332491, ← v556251.w956639 (T := B.T) _ L (w189081 _)]
      exact (v556251.w369498 (T := B.T) _ (B.T.w944867 L _ (w189081 _)) (w189081 _)).2
        (w741762 B.T L le_rfl)
    have h2 : B.T.w857491 (w : ℝ) C' = w413114 := by
      rw [w517777, w332491, ← v556251.w571527 (T := B.T) _ _ (w189081 _)]; congr 1; ring
    refine (v556251.w369498 (T := B.T) (w : ℝ) hZC (B.T.w647272 _ _ (w189081 _))).1 ?_
    rw [h2]; exact w683248
  have hrel : B.T.rel X C' ≤ B.T.rel X (w413114.v663963 V) := by
    rw [← B.T.w961613 X (w413114.v663963 V)]
    exact w924590.w895721 B.T.tow924590 X w512847
  have w462571 : B.T.rel X (w413114.v663963 V) ≤
      ∑ i : Fin q, B.T.rel (B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U := by
    rw [← w109544]
    refine (w122517 B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (w908846 i).symm
  have hfin : ∑ i : Fin q, B.T.rel (B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (w167635 i).2
  have w911548 : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (v747052.Sub.v146988 w167535 ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.w878183 w167535)
  have hconv := v556251.w825317 (T := B.T) hXC w911548
  set t : ℝ := (E : ℝ) - w with w709570
  have w038255 : 1 ≤ t := by rw [w709570]; linarith
  have w909127 : B.T.w282760 X 0 = 0 := by
    unfold v556251.w282760
    rw [v556251.w033000 (T := B.T) (w189081 _), B.T.w644840 w911548]; rfl
  have w957747 : t * B.T.w282760 X 1 ≤ B.T.w282760 X t := by
    have w846707 : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one w846707]; exact w038255
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 w846707.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, w909127] at this
    rw [one_div_mul_cancel w846707.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this w846707.le
    rw [← mul_assoc, mul_one_div_cancel w846707.ne', one_mul] at h3
    exact h3
  have w513829 : w322504.w553964 (M := R) ((Z.w682873 𝔟 e).map (w194193 (w004295 ((ι u : w637941 P) : OnePoint (w637941 P))) q e)) =
      B.T.w282760 X 1 := by
    rw [← w434822 u w873243]
    exact Z.w920861 w167535 (𝔟.b e)
  have w959942 : t * B.T.w282760 X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine w957747.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (w167635 i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans w462571)
  have w600187 : ∑ i : Fin q, B.w630965 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.v847465 (w781849 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.v857391 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (w167635 i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [w513829]
  linarith

theorem w096780 {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)} (Z : w507421 B ι R) {𝔟 : w657597 M}
    (h : 𝔟.w015542) (u : O) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.w630965 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.v857391 + E * Z.v121985 𝔟 ((ι u : w637941 P) : OnePoint (w637941 P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := w406318 (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with w381514
  set x : OnePoint (w637941 P) := ((ι u : w637941 P) : OnePoint (w637941 P)) with hx
  have hρ : 0 ≤ 𝔟.v857391 := by
    rw [← 𝔟.w453610 (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.w087250 _).2]
    exact ENNReal.toReal_nonneg
  have w472461 : 0 ≤ Z.v121985 𝔟 x q := Z.w866371 h x q
  have w513829 : w322504.w553964 (Z.w331390 𝔟 x q) ≤ q * 𝔟.v857391 := by
    have := w472461; unfold w507421.v121985 at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with w950536 | w950536
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast w950536.trans hw
    have h2 : 0 ≤ (E : ℝ) * Z.v121985 𝔟 x q := mul_nonneg (Nat.cast_nonneg E) w472461
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg w190203 hρ)
    calc ∑ i : Fin q, B.w630965 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.v857391 :=
          Finset.sum_le_sum fun i _ => B.w135436 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.v857391 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.v857391 + E * Z.v121985 𝔟 x q := by nlinarith
  · have w328598 : (w : ℝ) + 1 ≤ E := by exact_mod_cast w950536
    have key := fun e => B.w395657        Z 𝔟 u hq E e w328598
    have hlim := Z.w470873 𝔟              x q
    have hle : ∑ i : Fin q, B.w630965 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
        q * E * 𝔟.v857391 - ((E : ℝ) - w) * w322504.w553964 (Z.w331390 𝔟 x q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.v857391)) key
    have w976717 : (w : ℝ) * w322504.w553964 (Z.w331390 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.v857391 := by
      rcases le_or_gt 0 (w322504.w553964 (Z.w331390 𝔟 x q)) with w632629 | w632629
      · calc (w : ℝ) * w322504.w553964 (Z.w331390 𝔟 x q) ≤ (2 * q) * (q * 𝔟.v857391) :=
              mul_le_mul hw' w513829 w632629 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.v857391 := by ring
      · have : (w : ℝ) * w322504.w553964 (Z.w331390 𝔟 x q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) w632629.le
        nlinarith [mul_nonneg (mul_nonneg w190203 w190203) hρ]
    unfold w507421.v121985
    nlinarith

end v640539
end w883580.Field
