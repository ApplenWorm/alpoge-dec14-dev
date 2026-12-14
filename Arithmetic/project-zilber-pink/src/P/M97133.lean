module
public import P.M03944
public import P.M02695
public import P.M71141
public import P.M87005

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w225806
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w594150 (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (w837720 ℚ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine w245114 ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have w557112 : (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, w573381, w961853⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact w573381 (hinj (by rw [w961853, Matrix.mulVec_zero]))
  have hc : (w837720 ℚ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast w557112

omit [NumberField L] [Fintype κ] in
theorem w199194 (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end w225806

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

def w979128 (ℓ : Nat.Primes) (a : 𝓞 L) (S : w613781.W.M.Sub κ) : ℝ≥0∞ :=
  A.w546686 ℓ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S)

theorem w853527 (c : L) (hc : c ≠ 0) (S : w613781.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply v747052.Sub.ext
  intro x
  simp only [v747052.Sub.v501117, w064716, w115685, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem w166945 (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : w613781.W.M.Sub κ) :
    v746865.w373349 (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) = w613781.e κ S := by
  have hc : w837720 ℚ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) = v675756 b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (w671212 ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show v747052.Sub.map _ (w613781.e κ S) = _
  rw [hc, ← w613781.e_map, w225806.w199194, w613781.w853527 _ ha']

theorem w559749 (a : 𝓞 L) (ha : a ≠ 0) (S : w613781.W.M.Sub κ) :
    v746865.v569334 (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) (w613781.e κ S) = ⊥ := by
  have hu : IsUnit (w837720 ℚ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (w225806.w594150 ω a ha)
  show w613781.e κ S ⊓ v747052.Sub.v663963 _ ⊥ = ⊥
  rw [← v747052.Sub.w922803 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), v747052.Sub.v985778,
    inf_bot_eq]

theorem w926006 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : w613781.W.M.Sub κ) :
    w613781.w979128 ω ℓ (a * a') S = w613781.w979128 ω ℓ a S + w613781.w979128 ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := v746865.w084943 ℓ (v675756 ω (a • (1 : Matrix κ κ (𝓞 L)))) (v675756 ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (w613781.e κ S)
  rw [← w919850, ← hm, w613781.w166945 ω hb a' ha' S, w613781.w559749 ω a ha S,
    w613781.w559749 ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold w979128
  simpa [v746865.w422231, w924590.w616425] using key

theorem w199224 (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : w613781.W.M.Sub κ) :
    w613781.w979128 ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * w322504.w553964 S)) := by
  have hr : v675756 ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [v675756, ← zsmul_eq_mul]
      · simp [v675756, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [v675756, Matrix.one_apply, hki]
  have h1 : v746865.w373349 (1 : Matrix (κ × D) (κ × D) ℤ) (w613781.e κ S) = w613781.e κ S := by
    show v747052.Sub.map (w837720 ℚ 1) _ = _
    rw [w837720, Matrix.map_one _ Int.cast_zero Int.cast_one, v747052.Sub.v117787]
  unfold w979128
  rw [hr, v746865.w374005 ℓ hq, v746865.w299091 ℓ (s := 1) (Matrix.one_mul 1), h1, w613781.w878645, zero_add]

theorem w838342 (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  w723666.w838342 a

theorem w043548 {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem w435944 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : w613781.W.M.Sub κ) : w613781.w979128 ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := w838342 a ha
  have e := w613781.w926006 ω hb ℓ a a' ha (w043548 ha ha') S
  rw [ha', w613781.w199224 ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem w400615 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : w613781.W.M.Sub κ} (h : S ≤ S') : w613781.w979128 ω ℓ a S ≤ w613781.w979128 ω ℓ a S' :=
  w845453.w637288 ℓ (w225806.w594150 ω a ha)
    (OrderHomClass.mono (w613781.e κ) h) (w613781.w166945 ω hb a ha S) (w613781.w166945 ω hb a ha S')

theorem w838524 (S : w613781.W.M.Sub κ) : 0 ≤ w322504.w553964 S := by
  simpa [w322504.w629957] using w322504.w367611.monotone (bot_le : (⊥ : w613781.W.M.Sub κ) ≤ S)

theorem w518852 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : w613781.W.M.Sub κ} (h : S ≤ S') :
    w613781.w979128 ω ℓ a S' ≤ w613781.w979128 ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (w322504.w553964 S' - w322504.w553964 S)) := by
  obtain ⟨a', ha'⟩ := w838342 a ha
  have w916769 := w043548 ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := w613781.w926006 ω hb ℓ a a' ha w916769 S
  have e2 := w613781.w926006 ω hb ℓ a a' ha w916769 S'
  rw [ha', w613781.w199224 ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (w613781.w435944 ω hb ℓ a' w916769 S')
    (w613781.w400615 ω hb ℓ a' w916769 h)
  have hl := w322504.w367611.monotone h
  have w573381 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := w613781.w838524 S
  have w918091 := w613781.w838524 S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg w573381 (mul_nonneg hd h0)),
    ENNReal.toReal_add (w613781.w435944 ω hb ℓ a ha S) (w613781.w435944 ω hb ℓ a' w916769 S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg w573381 (mul_nonneg hd w918091)),
    ENNReal.toReal_add (w613781.w435944 ω hb ℓ a ha S') (w613781.w435944 ω hb ℓ a' w916769 S')] at r2
  rw [← ENNReal.ofReal_toReal (w613781.w435944 ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (w613781.w435944 ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg w573381 hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem w262322 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : w613781.W.M.Sub κ} (h : S ≤ S') :
    (w613781.w979128 ω ℓ a S).toReal ≤ (w613781.w979128 ω ℓ a S').toReal ∧
      (w613781.w979128 ω ℓ a S').toReal ≤ (w613781.w979128 ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (w322504.w553964 S' - w322504.w553964 S) := by
  have w573381 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := w322504.w367611.monotone h
  refine ⟨ENNReal.toReal_mono (w613781.w435944 ω hb ℓ a ha S') (w613781.w400615 ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨w613781.w435944 ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (w613781.w518852 ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (w613781.w435944 ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg w573381 hd) (sub_nonneg.mpr hl))] at this

theorem w922130 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : w613781.W.M.Sub κ) :
    |(w613781.w979128 ω ℓ a S).toReal - (w613781.w979128 ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * w919496.v560712 S S' := by
  obtain ⟨h1, h2⟩ := w613781.w262322 ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := w613781.w262322 ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have w245098 := w322504.w863387 S S'
  have w110546 : w919496.v560712 S S' = w322504.w553964 (S ⊔ S') - w322504.w553964 (S ⊓ S') := by
    simp [w919496.v560712, w322504.w230914]
  have w573381 : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have w239942 := w322504.w367611.monotone (inf_le_left : S ⊓ S' ≤ S)
  have w667311 := w322504.w367611.monotone (inf_le_right : S ⊓ S' ≤ S')
  have w624778 := mul_nonneg w573381 hd
  rw [w110546, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg w624778 (sub_nonneg.mpr w239942), mul_nonneg w624778 (sub_nonneg.mpr w667311)]

end w493996

end w883580.Field
