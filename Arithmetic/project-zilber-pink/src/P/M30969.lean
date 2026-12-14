module

public import P.M08553
public import P.M51405
public import P.M85005

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

private theorem w466419 (v : ℤ) {q : ℕ} (e : ℕ) (i : Fin q) :
    w996693 ℤ (fun _ : Unit => i) * w357466 (P : ℕ) v q e = w645948.ev (v + (P : ℕ) * (i : ℕ)) e := by
  ext k j
  simp [Matrix.mul_apply, w996693, w357466, w645948.w606511]

private theorem w405884 (T : v556251) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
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

private theorem w576199 (v : ℤ) : w392221 P (v : ZMod P) = (v : w637941 P) := by
  unfold w392221
  rw [ZMod.natCast_val, ZMod.cast_intCast]
  exact dvd_refl _

private theorem w144207 (v : ℤ) (q e : ℕ) :
    w194193 (w004295 (w155892 P (v : ZMod P))) q e =
      w837720 (w637941 P) (trunc ℤ q e * w741098 !![(1 : ℤ), v; 0, 1] e) := by
  have hg : (w004295 (w155892 P (v : ZMod P)) : Matrix (Fin 2) (Fin 2) (w637941 P)) = !![1, -(v : w637941 P); 0, 1] := by
    simp [w004295, w155892, w576199]
  have hinv : (w741098 (w004295 (w155892 P (v : ZMod P))) e)⁻¹ = w741098 !![(1 : w637941 P), (v : w637941 P); 0, 1] e := by
    apply Matrix.inv_eq_left_inv
    rw [← w582074, hg, Matrix.mul_fin_two, ← w593872 (A := w637941 P) e]
    congr 1
    rw [Matrix.one_fin_two]
    simp
  unfold w194193
  rw [hinv]
  show _ = (trunc ℤ q e * w741098 !![(1 : ℤ), v; 0, 1] e).map (Int.castRingHom (w637941 P))
  rw [Matrix.map_mul, w902598]
  congr 1
  · ext i j
    simp [trunc]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem w868894 (T : v556251) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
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

private theorem w569180 {q e : ℕ} {w167535 M : Matrix (Fin q) (Fin e) ℤ} (h : ∀ i j, ((P : ℕ) : ℤ) ∣ w167535 i j - M i j) :
    w837720 (w637941 P) w167535 = w837720 (w637941 P) M := by
  ext i j
  simp only [w837720, Matrix.map_apply]
  have := (CharP.intCast_eq_zero_iff (w637941 P) (P : ℕ) _).2 (h i j)
  push_cast at this
  exact sub_eq_zero.1 this

private theorem w395657 (𝔟 : w657597 A.M) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (w950536 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, w630965 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
      q * E * 𝔟.v857391 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        w322504.w553964 (M := (A.res P).M) ((w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P (v : ZMod P))) q e)) := by
  classical
  obtain ⟨w167535, V, L, w960514, w833823, w873243, -⟩ := w565020 (P : ℕ) P.2 v hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := A.w199037 P (𝔟.b e) with w677583
  set w820043 := w357466 (P : ℕ) v q e with w170356
  have hSP : (A.pl P).T.v229830 S := (A.w087250 P (𝔟.b e)).1
  have w189081 : ∀ (ι : Type) [Fintype ι], (A.pl P).T.o.pow ι ∈ (A.pl P).T.C ι := fun ι _ => (A.pl P).T.w455080 ι ((A.pl P).T.w217317 ι)
  set U : (A.pl P).T.Sub Unit := (A.pl P).T.w857491 (E : ℝ) ((A.pl P).T.o.pow Unit) with hU
  have w167635 : ∀ i : Fin q, w630965 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ((A.pl P).T.rel (S.map (w645948.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ E * 𝔟.v857391 ∧
      (A.pl P).T.rel (S.map (w645948.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ := by
    intro i
    set s : ℤ := v + (P : ℕ) * (i : ℕ) with hs
    set I := A.w199037 P (𝔟.v892529 ((s : ℚ), 1)) with w414730
    have hIP : (A.pl P).T.v229830 I := (A.w087250 P _).1
    have w992356 : (A.pl P).T.v857391 I = 𝔟.v857391 := by
      rw [w414730, (A.w087250 P _).2, 𝔟.w453610 (p := ((s : ℚ), 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.v857391 := w992356 ▸ ENNReal.toReal_nonneg
    have hY : S.map (w645948.ev s e) ≤ I := by
      refine (A.w536965 P (w645948.ev s e) (𝔟.b e)).trans ((A.w199037 P).monotone ?_)
      rw [w645948.w408247]
      exact le_iSup (fun e => (𝔟.b e).map (w781849 ((s : ℚ), 1) e)) e
    have hsum := w645948.w382817 (T := (A.pl P).T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [w992356] at hsum
    have w713276 : (A.pl P).T.rel I (S.map (w645948.ev s e) ⊔ (A.pl P).T.w857491 (E : ℝ) I) + (A.pl P).T.rel (S.map (w645948.ev s e)) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 w713276
    refine ⟨?_, h2⟩
    have w227857 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at w227857
    have hle : w630965 P 𝔟 s E ≤ ((A.pl P).T.rel I (S.map (w645948.ev s e) ⊔ (A.pl P).T.w857491 (E : ℝ) I)).toReal := by
      unfold w630965
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have w908846 : ∀ i : Fin q, (A.pl P).T.rel (S.map (w645948.ev (v + (P : ℕ) * (i : ℕ)) e)) U =
      (A.pl P).T.rel S (U.v663963 (w996693 ℤ (fun _ : Unit => i) * w820043)) := by
    intro i
    rw [w170356, w466419, w924590.v817723 (A.pl P).T.tow924590]
  set B := (A.pl P).T.w857491 (E : ℝ) ((A.pl P).T.o.pow (Fin q)) with w332491
  set C' := (A.pl P).T.w857491 ((E : ℝ) - w) ((A.pl P).T.o.pow (Fin q)) with w517777
  have w109544 : U.pow (Fin q) = B := by
    rw [hU, w332491, v556251.w972527, v556251.w943659 (T := (A.pl P).T) _ (by simpa [v556251.w972527] using w189081 Unit)]
  have hBC : B ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.w647272 _ _ (w189081 _)
  have w512847 : S ⊓ B.v663963 w820043 ≤ C'.v663963 w167535 := by
    set Z := S ⊓ B.v663963 w820043 with w508491
    have hZC : Z ∈ (A.pl P).T.C (Fin e) := (A.pl P).T.w088030 w820043 S hSP.1 B hBC
    have hXC : Z.map w167535 ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.w944867 w167535 Z hZC
    have w090455 : (Z.map w167535).map V ≤ B := by
      rw [v747052.Sub.v708928, ← w960514]; exact v747052.Sub.w122697.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have w351557 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have w083233 : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [w083233, padicValInt.of_nat]
    have hell : v747052.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        (Z.map w167535) = (A.pl P).T.w857491 (w : ℝ) (Z.map w167535) := by
      rw [A.w282760 P (Z.map w167535) hXC _ hc0, w351557]
    have w683248 : (A.pl P).T.w857491 (w : ℝ) (Z.map w167535) ≤ B := by
      rw [← hell]
      calc v747052.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
            (Z.map w167535) = ((Z.map w167535).map V).map L := by rw [v747052.Sub.v708928 L V (Z.map w167535), w833823]
        _ ≤ B.map L := v747052.Sub.v146988 L w090455
        _ ≤ B := by
          rw [w332491, ← v556251.w956639 (T := (A.pl P).T) _ L (w189081 _)]
          exact (v556251.w369498 (T := (A.pl P).T) _ ((A.pl P).T.w944867 L _ (w189081 _)) (w189081 _)).2 (w868894 (A.pl P).T L le_rfl)
    have hX : Z.map w167535 ≤ C' := by
      have h2 : (A.pl P).T.w857491 (w : ℝ) C' = B := by
        rw [w517777, w332491, ← v556251.w571527 (T := (A.pl P).T) _ _ (w189081 _)]; congr 1; ring
      refine (v556251.w369498 (T := (A.pl P).T) (w : ℝ) hXC ((A.pl P).T.w647272 _ _ (w189081 _))).1 ?_
      rw [h2]; exact w683248
    exact v747052.Sub.w122697.1 hX
  have hrel : (A.pl P).T.rel (S.map w167535) C' ≤ (A.pl P).T.rel S (B.v663963 w820043) := by
    rw [w924590.v817723 (A.pl P).T.tow924590, ← (A.pl P).T.w961613 S (B.v663963 w820043)]
    exact w924590.w895721 (A.pl P).T.tow924590 S w512847
  have w462571 : (A.pl P).T.rel S (B.v663963 w820043) ≤ ∑ i : Fin q, (A.pl P).T.rel (S.map (w645948.ev (v + (P : ℕ) * (i : ℕ)) e)) U := by
    rw [← w109544]
    refine (w405884 (A.pl P).T S U w820043).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (w908846 i).symm
  have hfin : ∑ i : Fin q, (A.pl P).T.rel (S.map (w645948.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (w167635 i).2
  set X := S.map w167535 with w836095
  have w090783 : X ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.w944867 w167535 S hSP.1
  have w911548 : X ≤ (A.pl P).T.o.pow (Fin q) := w868894 (A.pl P).T w167535 hSP.2.1
  have hconv := v556251.w825317 (T := (A.pl P).T) w090783 w911548
  set t : ℝ := (E : ℝ) - w with w709570
  have w038255 : 1 ≤ t := by rw [w709570]; linarith
  have w909127 : (A.pl P).T.w282760 X 0 = 0 := by
    unfold v556251.w282760
    rw [v556251.w033000 (T := (A.pl P).T) (w189081 _), (A.pl P).T.w644840 w911548]; rfl
  have w957747 : t * (A.pl P).T.w282760 X 1 ≤ (A.pl P).T.w282760 X t := by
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
  have w513829 : w322504.w553964 (M := (A.res P).M) ((w682873 P 𝔟 e).map (w194193 (w004295 (w155892 P (v : ZMod P))) q e)) =
      (A.pl P).T.w282760 X 1 := by
    rw [w144207, ← w569180 P w873243]
    exact w405581 P w167535 (𝔟.b e)
  have w959942 : t * (A.pl P).T.w282760 X 1 ≤ ∑ i : Fin q, ((A.pl P).T.rel (S.map (w645948.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal := by
    refine w957747.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (w167635 i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans w462571)
  have w600187 : ∑ i : Fin q, w630965 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ∑ i : Fin q, ((A.pl P).T.rel (S.map (w645948.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ q * E * 𝔟.v857391 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (w167635 i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [w513829]
  linarith

theorem w096780 {𝔟 : w657597 A.M} (h : 𝔟.w015542) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, w630965 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ 2 * q ^ 2 * 𝔟.v857391 + E * v121985 P 𝔟 (v : ZMod P) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := w565020 (P : ℕ) P.2 v hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with w381514
  have hρ : 0 ≤ 𝔟.v857391 := by
    rw [← 𝔟.w453610 (p := ((0 : ℚ), (1 : ℚ))) (by simp), ← (A.w087250 P _).2]
    exact ENNReal.toReal_nonneg
  have w472461 : 0 ≤ v121985 P 𝔟 (v : ZMod P) q := w866371 P h _ q
  have w513829 : w322504.w553964 (w331390 P 𝔟 (v : ZMod P) q) ≤ q * 𝔟.v857391 := by
    have := w472461; unfold v121985 at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with w950536 | w950536
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast w950536.trans hw
    have h2 : 0 ≤ (E : ℝ) * v121985 P 𝔟 (v : ZMod P) q := mul_nonneg (Nat.cast_nonneg E) w472461
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg w190203 hρ)
    calc ∑ i : Fin q, w630965 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.v857391 :=
          Finset.sum_le_sum fun i _ => w135436 P 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.v857391 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.v857391 + E * v121985 P 𝔟 (v : ZMod P) q := by nlinarith
  · have w328598 : (w : ℝ) + 1 ≤ E := by exact_mod_cast w950536
    have key := fun e => w395657          P 𝔟 v hq E e w328598
    have hlim := w470873 P 𝔟              (v : ZMod P) q
    have hle : ∑ i : Fin q, w630965 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
        q * E * 𝔟.v857391 - ((E : ℝ) - w) * w322504.w553964 (w331390 P 𝔟 (v : ZMod P) q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.v857391)) key
    have w976717 : (w : ℝ) * w322504.w553964 (w331390 P 𝔟 (v : ZMod P) q) ≤ 2 * q ^ 2 * 𝔟.v857391 := by
      rcases le_or_gt 0 (w322504.w553964 (w331390 P 𝔟 (v : ZMod P) q)) with w632629 | w632629
      · calc (w : ℝ) * w322504.w553964 (w331390 P 𝔟 (v : ZMod P) q) ≤ (2 * q) * (q * 𝔟.v857391) :=
              mul_le_mul hw' w513829 w632629 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.v857391 := by ring
      · have : (w : ℝ) * w322504.w553964 (w331390 P 𝔟 (v : ZMod P) q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) w632629.le
        nlinarith [mul_nonneg (mul_nonneg w190203 w190203) hρ]
    unfold v121985
    nlinarith

end w883580
