module
public import P.M57794
public import P.M11413
public import P.M21259
public import P.M26018
public import P.M34293
public import P.M93467
public import P.M02695
public import P.M43925

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466

namespace w094157

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w199047 {κ ι : Type} [Fintype ι] {t : Matrix κ ι (𝓞 L)}
    (ht : Function.Injective (toF t : Matrix κ ι L).mulVec) : Function.Injective t.mulVec := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have key : ∀ w : ι → 𝓞 L, (toF t : Matrix κ ι L).mulVec (fun i => algebraMap (𝓞 L) L (w i)) =
      fun j => algebraMap (𝓞 L) L (t.mulVec w j) := by
    intro w
    funext j
    exact (RingHom.map_mulVec (algebraMap (𝓞 L) L) t w j).symm
  have h2 : (fun j => algebraMap (𝓞 L) L (t.mulVec x j)) = fun j => algebraMap (𝓞 L) L (t.mulVec y j) := by
    rw [hxy]
  have h1 := ht ((key x).trans (h2.trans (key y).symm))
  funext i
  exact hinj (congrFun h1 i)

theorem w336990 : ∃ A : ℝ, 1 ≤ A ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (g : Matrix κ' κ (𝓞 L))
    (X : ℝ), (∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ X) → w027489 (w837720 ℚ (v675756 h.ω g)) (A * X) := by
  obtain ⟨c0, hc0, w721131⟩ := w110590 h.ω
  set S : ℝ := ∑ d, NumberField.house ((h.ω d : 𝓞 L) : L) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => NumberField.house_nonneg _
  refine ⟨c0 * S + 1, by nlinarith [mul_nonneg hc0 hS0], ?_⟩
  intro κ κ' _ _ g X hX p q
  show |(((h.ω.repr (g p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast]
  refine (w721131 _ _).trans ?_
  have w966046 : 0 ≤ X := (NumberField.house_nonneg _).trans (hX p.1 q.1)
  have hw : NumberField.house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
    Finset.single_le_sum (f := fun d => NumberField.house ((h.ω d : 𝓞 L) : L))
      (fun d _ => NumberField.house_nonneg _) (Finset.mem_univ q.2)
  have hm : NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ X * S := by
    have hmul : (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) = ((g p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by
      push_cast; rfl
    rw [hmul]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul (hX p.1 q.1) hw (NumberField.house_nonneg _) w966046)
  calc c0 * NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ c0 * (X * S) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ ≤ (c0 * S + 1) * X := by nlinarith [mul_nonneg hc0 hS0]

theorem w938415 {κ κ' : Type} {t : Matrix κ' κ ℚ} {N N' : ℝ} (ht : w027489 t N) (hN : N ≤ N') :
    w027489 t N' := fun i j => (ht i j).trans hN

theorem w860125 {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (k b : ℕ) (hb : 1 ≤ b) :
    1 ≤ ⌈A * K ^ w779527 k b⌉₊ ∧
      Real.log (⌈A * K ^ w779527 k b⌉₊ : ℝ) ≤ (Real.log (2 * A) + 2 * k * Real.log K) * b := by
  have w344882 : 1 ≤ K ^ w779527 k b := one_le_pow₀ hK
  have hY : 1 ≤ A * K ^ w779527 k b := by nlinarith
  have hc : A * K ^ w779527 k b ≤ (⌈A * K ^ w779527 k b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hY.trans hc), ?_⟩
  have hlt : (⌈A * K ^ w779527 k b⌉₊ : ℝ) < A * K ^ w779527 k b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Real.log (⌈A * K ^ w779527 k b⌉₊ : ℝ) ≤ Real.log (2 * A * K ^ w779527 k b) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have w758808 : ((w779527 k b : ℕ) : ℝ) = 2 * k * b := by simp [w779527]
  rw [w758808] at h1
  have w403622 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have w194647 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h3 := mul_le_mul_of_nonneg_left hb' w403622
  nlinarith

theorem w487186 {k b n1 w570428 d : ℕ} (hn : n1 + 2 * w570428 = 6 * k * b) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    3 * w894435 (n1 + 2 * w570428) + 3 * ((n1 : ℝ) + 2 * (w570428 : ℝ)) * Real.log d ≤
      18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log d) / Real.log 2) * b * Real.log (2 * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w667311 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have w978522 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have w760782 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlk : 0 ≤ Real.log (6 * (k + 1)) := Real.log_nonneg (by linarith)
  have hnR : ((n1 : ℝ) + 2 * (w570428 : ℝ)) = 6 * k * b := by exact_mod_cast hn
  set S := Real.log (6 * (k + 1)) + Real.log d with w677583
  have hS : 0 ≤ S := add_nonneg hlk w760782
  have h0 : (0 : ℝ) ≤ 6 * k * b := by positivity
  have w575453 : w894435 (n1 + 2 * w570428) ≤ 6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1))) := by
    unfold w894435
    rw [hn]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log (2 * (6 * k    * b)) ≤ Real.log (2 * b) + Real.log (6 * (k + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left   h1 h0
  have w762077 : S ≤ S / Real.log 2 * Real.log (2 * b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ w667311]
    exact mul_le_mul_of_nonneg_left w978522 hS
  calc 3 * w894435 (n1 + 2 * w570428) + 3 * ((n1 : ℝ) + 2 * (w570428 : ℝ)) * Real.log d
      ≤ 3 * (6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1)))) + 3 * (6 * k * b) * Real.log d := by
        rw [hnR]; linarith
    _ = 18 * k * b * (Real.log (2 * b) + S) := by rw [w677583]; ring
    _ ≤ 18 * k * b * (Real.log (2 * b) + S / Real.log 2 * Real.log (2 * b)) := by
        have : (0 : ℝ) ≤ 18 * k * b := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

theorem v916809 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (X : h.W.M.Sub ι) : v747052.Sub.map (c • t) X = v747052.Sub.map t X := by
  apply Subtype.ext
  ext y
  rw [v747052.Sub.v501117, v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, X.1.smul_mem c hx, by rw [w357961.w744018, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, X.1.smul_mem _ hx, ?_⟩
    rw [w357961.w744018, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

end w094157

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w271932 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.w555175 k), E.H ≤ H → E.w932892 (0, 1) → ∀ b : ℕ, 1 ≤ b →
    ∀ z u : Fin k → h.W.M.F, h.W.v968609 (v515891 h z b) → h.W.v968609 (v515891 h u b) →
      v231836 h E u b - C * b * ((w322504.w553964 (v515891 h z b) - w322504.w553964 (v515891 h z b ⊓ v515891 h u b)) +
          (w322504.w553964 (v515891 h u b) - w322504.w553964 (v515891 h z b ⊓ v515891 h u b))) - C * b * Real.log (2 * b) ≤
        v231836 h E z b := by
  classical
  obtain ⟨w153377, w084730, hpp⟩ := w162149 (h := h) k H
  obtain ⟨Cb, w155199, w917417⟩ := w187976.w234146 h k H
  obtain ⟨A, hA, hnorm⟩ := w094157.w336990 h
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w152520 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hK2 : 1 ≤ 2 * (2 * (H : ℝ) + 1) * Cb := by nlinarith
  obtain ⟨c1, hc1, w239942⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * w153377 ^ w779527 k b⌉₊ ∧ Real.log (⌈A * w153377 ^ w779527 k b⌉₊ : ℝ) ≤ c1 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log w153377,
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg w084730)),
      fun b hb => w094157.w860125 hA w084730 k b hb⟩
  obtain ⟨c2, w009678, w667311⟩ : ∃ c2 : ℝ, 0 ≤ c2 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ w779527 k b⌉₊ ∧
        Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ w779527 k b⌉₊ : ℝ) ≤ c2 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log (2 * (2 * (H : ℝ) + 1) * Cb),
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hK2)),
      fun b hb => w094157.w860125 hA hK2 k b hb⟩
  have hd : 1 ≤ Fintype.card h.D := by
    have w713276 : Nonempty h.D := h.ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨w145145, w906346, hm⟩ : ∃ w145145 : ℝ, 0 ≤ w145145 ∧ ∀ b n1 w570428 : ℕ, n1 + 2 * w570428 = 6 * k * b → 1 ≤ b →
      3 * w894435 (n1 + 2 * w570428) + 3 * ((n1 : ℝ) + 2 * (w570428 : ℝ)) * Real.log (Fintype.card h.D) ≤
        w145145 * b * Real.log (2 * b) := by
    have w667311 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hS : 0 ≤ (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2 :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by exact_mod_cast hd))) w667311.le
    exact ⟨18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2),
      by positivity, fun b n1 w570428 hn hb => w094157.w487186 hn hd hb⟩
  refine ⟨c1 + c2 + 2 * w145145, by positivity, ?_⟩
  intro E w271495 h₀ b hb z u hz hu
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have w055743 : (0 : ℝ) ≤ b := by linarith
  obtain ⟨Q, hQ, w261472⟩ := hpp E w271495 h₀ b
  have hc : ((((w304344 E).coeff 0 : 𝓞 L) : L) ^ w779527 k b) ≠ 0 := pow_ne_zero _ (w453591.w165225 E h₀)
  have w246785 : Function.Injective (Matrix.mulVec (((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) * (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L))) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact w453591.w014343 E b
  have w461795 : (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) * (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) * (toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) =
      ((((w304344 E).coeff 0 : 𝓞 L) : L) ^ w779527 k b) • ((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
        (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L)) := by
    rw [Matrix.mul_assoc, show (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) *
        (toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) =
        ((((w304344 E).coeff 0 : 𝓞 L) : L) ^ w779527 k b) • (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) from hQ,
      Matrix.mul_smul]
  have w743560 : Function.Injective (toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L).mulVec := by
    intro x y hxy
    apply w246785
    have h1 := congrArg (fun w => Matrix.mulVec (((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) * (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L)) w) hxy
    simp only [Matrix.mulVec_mulVec, w461795, Matrix.smul_mulVec] at h1
    exact smul_right_injective _ hc h1
  have w098321 : Function.Injective (Matrix.mulVec (((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) * (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L))) := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact w319268 (h := h) E h₀ b (w309075 (h := h) E b hxy)
  have w971403 : (toF (v042171 E b * w128421 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) =
      (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) * (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) := Matrix.map_mul
  have w061053 := w245114 h.ω (w094157.w199047 w743560)
  have w642015 := w245114 h.ω
    (w094157.w199047 (t := v042171 E b * w128421 E b) (by rw [w971403]; exact w098321))
  obtain ⟨hN1, w502370⟩ := w239942 b hb
  have w841986 : w027489 (w837720 ℚ (v675756 h.ω Q)) ((⌈A * w153377 ^ w779527 k b⌉₊ : ℕ) : ℝ) :=
    w094157.w938415 (hnorm Q (w153377 ^ w779527 k b) w261472) (Nat.le_ceil _)
  have w037095 : ∀ i j, NumberField.house (((v042171 E b * w128421 E b) i j : 𝓞 L) : L) ≤
      (2 * (2 * (H : ℝ) + 1) * Cb) ^ w779527 k b := by
    intro i j
    rw [Matrix.mul_apply]
    push_cast
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have w220495 : ∀ m, NumberField.house (((v042171 E b i m : 𝓞 L) : L) * ((w128421 E b m j : 𝓞 L) : L)) ≤
        (2 * (H : ℝ) + 1) ^ w779527 k b * Cb ^ w779527 k b := by
      intro m
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ (w917417 E w271495 b m j) (NumberField.house_nonneg _)
        (by positivity))
      refine (w469894 (h := h) E b i m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (E.H : ℝ) ≤ H := by exact_mod_cast w271495
      linarith
    refine (Finset.sum_le_sum fun m _ => w220495 m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((w779527 k b : ℕ) : ℝ) ≤ 2 ^ w779527 k b := by exact_mod_cast (Nat.lt_two_pow_self (n := w779527 k b)).le
    have w414959 : 0 ≤ Cb ^ w779527 k b := pow_nonneg (by linarith) _
    calc ((w779527 k b : ℕ) : ℝ) * ((2 * (H : ℝ) + 1) ^ w779527 k b * Cb ^ w779527 k b)
        ≤ 2 ^ w779527 k b * ((2 * (H : ℝ) + 1) ^ w779527 k b * Cb ^ w779527 k b) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) w414959)
      _ = (2 * (2 * (H : ℝ) + 1) * Cb) ^ w779527 k b := by rw [mul_pow, mul_pow]; ring
  obtain ⟨hN2, w203211⟩ := w667311 b hb
  have w900642 : w027489 (w837720 ℚ (v675756 h.ω (v042171 E b * w128421 E b)))
      ((⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ w779527 k b⌉₊ : ℕ) : ℝ) :=
    w094157.w938415 (hnorm _ _ w037095) (Nat.le_ceil _)
  have w869803 : h.W.v968609 (v515891 h z b ⊓ v515891 h u b) := v747052.v968609.inf hz hu
  have w843280 := w225366 (h := h) E h₀ z b Q hc hQ
  have w348982 := w225366 (h := h) E h₀ u b Q hc hQ
  have w690464 : h.W.v968609 (w528054 h E u b) := by rw [← w348982]; exact v747052.v968609.map _ hu
  have w187120 : h.W.v968609 (v747052.Sub.map (toF Q) (v515891 h z b ⊓ v515891 h u b)) := v747052.v968609.map _ w869803
  have w400025 : v747052.Sub.map (toF Q) (v515891 h z b ⊓ v515891 h u b) ≤ w528054 h E u b := by
    rw [← w348982]; exact v747052.Sub.v146988 _ inf_le_right
  have s1 := Ext.w653780 h.toExt hz w869803 inf_le_left Q w061053 hN1 w841986
  have s2 := Ext.w653780 h.toExt w690464 w187120 w400025 (v042171 E b * w128421 E b) w642015 hN2 w900642
  have w036682 : ∀ X : h.W.M.Sub (Fin k × Fin (2 * b)),
      v747052.Sub.map ((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
        (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L)) X ≤ X →
      (v747052.Sub.map (toF Q) X).map (toF (v042171 E b * w128421 E b)) = X := by
    intro X hX
    rw [v747052.Sub.v708928, w971403, w461795, w094157.v916809 h hc]
    exact w453591.w776822 (w453591.w014343 E b) hX
  have w437704 : v747052.Sub.map ((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
      (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L)) (v515891 h z b ⊓ v515891 h u b) ≤
        v515891 h z b ⊓ v515891 h u b :=
    le_inf ((v747052.Sub.v146988 _ inf_le_left).trans (w453591.w259770 E z b))
      ((v747052.Sub.v146988 _ inf_le_right).trans (w453591.w259770 E u b))
  rw [← w348982, w036682 _ (w453591.w259770 E u b), w036682 _ w437704] at s2
  have hmono := (w322504.w367611 (M := h.W.M) (ι := Fin k × Fin (2 * b))).monotone
  have w350689 : 0 ≤ w322504.w553964 (v515891 h z b) - w322504.w553964 (v515891 h z b ⊓ v515891 h u b) := sub_nonneg.2 (hmono inf_le_left)
  have w158765 : 0 ≤ w322504.w553964 (v515891 h u b) - w322504.w553964 (v515891 h z b ⊓ v515891 h u b) := sub_nonneg.2 (hmono inf_le_right)
  have w233969 := (w322504.w367611 (M := h.W.M) (ι := Fin (w779527 k b))).monotone
  have w996628 : 0 ≤ w322504.w553964 (v747052.Sub.map (toF Q) (v515891 h u b)) - w322504.w553964 (v747052.Sub.map (toF Q) (v515891 h z b ⊓ v515891 h u b)) :=
    sub_nonneg.2 (w233969 (v747052.Sub.v146988 _ inf_le_right))
  have w743941 : w322504.w553964 (v747052.Sub.map (toF Q) (v515891 h u b)) - w322504.w553964 (v747052.Sub.map (toF Q) (v515891 h z b ⊓ v515891 h u b)) ≤
      w322504.w553964 (v515891 h u b) - w322504.w553964 (v515891 h z b ⊓ v515891 h u b) := by
    have e1 := w322504.w361357 (toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) (v515891 h u b)
    have e2 := w322504.w361357 (toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) (v515891 h z b ⊓ v515891 h u b)
    have w694113 := hmono (inf_le_inf_right (v747052.Sub.v663963 (toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) ⊥)
      (inf_le_right : v515891 h z b ⊓ v515891 h u b ≤ v515891 h u b))
    linarith
  have hn1 : Fintype.card (Fin k × Fin (2 * b)) + 2 * Fintype.card (Fin (w779527 k b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, w779527]; ring
  have hn2 : Fintype.card (Fin (w779527 k b)) + 2 * Fintype.card (Fin k × Fin (2 * b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, w779527]; ring
  have m1 := hm b _ _ hn1 hb
  have w066881 := hm b _ _ hn2 hb
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have w380642 : 0 ≤ Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ w779527 k b⌉₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN2)
  have p1 := mul_le_mul_of_nonneg_left w502370 w350689
  have p2 := mul_le_mul_of_nonneg_right w743941 w380642
  have w042049 := mul_le_mul_of_nonneg_left w203211 w158765
  have w087246 := mul_nonneg (mul_nonneg hc1 w055743) w158765
  have w105579 := mul_nonneg (mul_nonneg w009678 w055743) w350689
  have w358612 := mul_nonneg (mul_nonneg w906346 w055743) w350689
  have w862949 := mul_nonneg (mul_nonneg w906346 w055743) w158765
  have w343697 := mul_nonneg (mul_nonneg hc1 w055743) hL
  have w330112 := mul_nonneg (mul_nonneg w009678 w055743) hL
  unfold v231836
  rw [← w843280, ← w348982]
  linarith

end w920300.v493898.w704916
