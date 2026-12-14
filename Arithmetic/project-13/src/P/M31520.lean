import P.M31223
import P.M17221

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

private def w239487 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem w211521 {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    v110816 b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  w898840.w097704 b t

private theorem w854701 {M : w322504.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (v747052.Sub.v361912 fun _ : J => B).v663963 (Matrix.blockDiagonal fun _ : J => t) = v747052.Sub.v361912 fun _ : J =>
        B.v663963 t :=
  v747052.Sub.ext fun x => by simp only [v747052.Sub.v205885, v747052.Sub.v089462, w898840.w710691]

namespace w493996
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω)

private theorem v598649 : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem w743783 {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : w322504.w553964 (S ⊓ T) = w322504.w553964 S := by
    have h3 := congrArg w322504.w553964 h1
    rw [E.st.w553964, E.st.w553964] at h3
    exact mul_left_cancel₀ v598649.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (w322504.w367611 hlt).ne h2)

private theorem w792893 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.w743783.1 h.le) (E.w743783.1 h.ge)

private theorem v322910 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.w792893 (by rw [map_bot (E.st.e ι), E.w196184]; exact v747052.Sub.w843876)

private theorem v211940 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.w792893 (by rw [map_inf (E.st.e ι), E.w196184, E.w196184, E.w196184]; exact v747052.Sub.w110780
                      (fun _ => U) fun _ => V)

private theorem v329848 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.w792893 (by rw [map_sup (E.st.e ι), E.w196184, E.w196184, E.w196184]; exact v747052.Sub.w875400
                      (fun _ => U) fun _ => V)

private theorem v249376 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.w792893 (by rw [E.st.map, E.w196184, E.w196184, w211521, w898840.w069134])

private theorem w083937 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.v663963 t) = (E.ext κ U).v663963 (t.map (algebraMap ℚ 𝔽)) :=
  E.w792893 (by rw [E.st.comap, E.w196184, E.w196184, w211521, w854701])

private theorem w585549 {ι : Type} [Fintype ι] (U : A.M.Sub ι) : w322504.w553964 (E.ext ι U) =
    w322504.w553964 U := by
  have h := E.st.w553964 (E.ext ι U)
  rw [E.w196184, w322504.w476142, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ v598649.ne' h).symm

private theorem w768471 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    w919496.v560712 (E.ext ι U) (E.ext ι V) = w919496.v560712 U V := by
  rw [w919496.v560712, w919496.v560712, ← E.v329848, ← E.v211940, w322504.w230914, w322504.w230914,
      w322504.w230914,
    w322504.w230914, E.w585549, E.w585549]

private theorem w807979 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018, v834731]
  exact S.1.smul_mem c hx

private theorem w969702 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem w545309 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (w239487 E.b ι) = S := by
  refine E.w792893 ?_
  rw [E.st.map, E.w196184]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, w573381, rfl⟩
    have key : w357961.v089970 A.M.W (v110816 E.b (w239487 E.b ι)) v =
        ∑ m, w357961.v089970 A.M.W (v110816 E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [w830422, Finset.sum_apply, v110816, w239487, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (v110816 E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.w807979 _ S)
    exact hle ⟨_, v747052.Sub.v089462.1 w573381 m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, v747052.Sub.v089462.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [w830422, v110816, w239487, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), w969702, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem w918207 {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : v747052.v968609 E.B.v160903 ι S) :
    v747052.v968609 A.v160903 (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.w196184]
    exact v747052.v968609.v361912 fun _ => v747052.v968609.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact v747052.v968609.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem w997313 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : v747052.v968609 A.v160903 ι U) :
    v747052.v968609 E.B.v160903 ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact v747052.v968609.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.v322910]; exact v747052.v968609.bot _
  | inf _ _ a b => rw [E.v211940]; exact a.inf b
  | sup _ _ a b => rw [E.v329848]; exact a.sup b
  | map t _ a => rw [E.v249376]; exact a.map _
  | comap t _ a => rw [E.w083937]; exact a.comap _

private theorem w335878 {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', v747052.v968609 E.B.v160903 ι S' ∧ w919496.v560712 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (w239487 E.b ι), (E.w997313 hY).map _, ?_⟩
  calc w919496.v560712 S ((E.ext _ Y).map (w239487 E.b ι))
      = w919496.v560712 ((E.ext _ (E.st.e ι S)).map (w239487 E.b ι))
          ((E.ext _ Y).map (w239487 E.b ι)) := by
        rw [E.w545309]
    _ ≤ w919496.v560712 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := w322504.w922967 _ _ _
    _ = w919496.v560712 (E.st.e ι S) Y := E.w768471 _ _
    _ < ε := hd

end w493996

theorem w791881 : w505718 := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.w918207 h, fun _ _ _ h => E.w997313 h, fun _ _ S ε hε =>
      E.w335878 S ε hε⟩

end w439130.w906888

end

namespace w439130.w906888
open NumberField Module NumberField.mixedEmbedding v896959
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma w093428 (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def w343985 (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma w069636 : 1 ≤ w343985 𝔽 := by
  unfold w343985
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma w239066 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma w756744 {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (w343985 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with w902749
  have hN : 1 ≤ N := w239066 hx
  set M := w343985 𝔽
  have hM : 1 ≤ M := w069636
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with w709570
  have w846707 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [w709570, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, w902749]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [w093428, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow w846707, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ w846707] at this
    exact this.le

private lemma w068938 (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, w068938 χ hmul ha k]
      push_cast
      ring

private lemma w061710 {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : v023688 q = Real.log |(q : ℝ)| := by
  rw [v023688, max_eq_right hq]

private lemma w197033 (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (w700477 : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * w168457 a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * w370835 a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := w239066 ha
  set M := w343985 𝔽
  have hM : 1 ≤ M := w069636
  have w463900 : w370835 a = Real.log N / d := by
    rw [w370835, w061710 hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := w756744 (pow_ne_zero k ha)
    have w333658 : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) w333658, w068938 χ hmul ha k]
      linarith [(w700477 z w333658).1]
    have w624311 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [w624311] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have w313712 : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : w168457 y ≤ (Real.log M + k * Real.log N) / d := by
      rw [w168457]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le w313712 hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (w700477 y hy0).2
    have h4 : c * w168457 y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [w463900]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem w191183 : w958682 := by
  intro 𝔽 _ _ χ c C hc hmul w700477 hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have w143865 : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := w239066 ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have w372449 : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have w055743 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact w143865 hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos w372449).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ w143865 h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha w055743, ← hb, hint n w143865, w061710 hN]
  have w412463 := w197033 χ c C hc hmul w700477 w055743
  have w476085 := w197033 χ c C hc hmul w700477 ha
  have hlb : w370835 b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [w370835, hnb, w061710 (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : w370835 a = Real.log |(n : ℝ)| / d := by
    rw [w370835, ← hn, w061710 hN]
  rw [hlb] at w412463
  rw [hla] at w476085 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast w372449
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at w412463
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm w476085
  linarith

end w439130.w906888
