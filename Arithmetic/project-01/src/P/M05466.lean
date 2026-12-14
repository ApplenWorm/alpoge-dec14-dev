import Mathlib
import P.M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w026855

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

noncomputable section

variable {F : Type*} [Field F]

theorem w441114 (y q : Fin 5 → F) (i : Fin 5) : aeval (w178212 y q) (w171756 i) = y i := by
  simp [w171756, w178212]

theorem w964719 (y q : Fin 5 → F) (i : Fin 5) : aeval (w178212 y q) (w827330 i) = q i := by
  simp only [w827330, w178212, aeval_X]
  exact Fin.append_right y q i

theorem w035839 (y q : Fin 5 → F) (b : Y) : aeval (w178212 y q) (bind₁ w171756 b) = aeval y b := by
  simp only [aeval_bind₁, w441114]

theorem w798421 (y q : Fin 5 → F) (b : Y) : aeval (w178212 y q) (w392162 b) = aeval y b :=
  w035839 y q b

theorem w400072 (y q : Fin 5 → F) : aeval (w178212 y q) w085355 = q 0 - y 0 := by
  simp [w085355, w441114, w964719]

theorem w074433 (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem w203844 [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (w178212 y q) (w022117 μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [w022117, map_sub, map_mul, map_natCast, map_sum, map_pow, w964719, w441114, w035839]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (w074433 F j)]

theorem w891055 (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (w178212 y q) (w543063 μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (w178212 y q) (w022117 μ (w733392.M.w645909 i)) := by
  simp [w543063, w400072]

theorem w806277 [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (w220509 μ T c).eval₂ (ev (w178212 y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (w733392.M.w645909 i))) * t ^ (j - μ - 1) := by
  simp only [w220509, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, w798421, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (w074433 F j)]
  simp

theorem w845182 (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem w812867 [CharZero F] (μ T : ℕ) (h : μ < T) (t w168633 : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * w168633 - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (w168633 - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
  have e1 : (T.factorial : F) * ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j =
      ∑ j ∈ Finset.range (μ + 1), (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
      ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : μ + 1 ≤ j := (Finset.mem_Ioo.1 hj).1
    have : t ^ j = t ^ (μ + 1) * t ^ (j - μ - 1) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [w845182 μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem w120335 [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (w178212 y q) (w543063 μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (w220509 μ T c).eval₂ (ev (w178212 y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (w733392.M.w645909 i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (w733392.M.w645909 i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with w467053
  have hB : (w220509 μ T c).eval₂ (ev (w178212 y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (w733392.M.w645909 i))) * t ^ (j - μ - 1) := by
    rw [w806277]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (w178212 y q) (w543063 μ c) - t ^ (μ + 1) *
        (w220509 μ T c).eval₂ (ev (w178212 y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (w178212 y q) (w022117 μ (w733392.M.w645909 i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (w733392.M.w645909 i))) * t ^ (j - μ - 1) := by
      rw [w891055, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w203844]
      linear_combination (c : F) ^ (i.val + 1) *
        w812867 μ T h t (q (w733392.M.w645909 i)) (fun j => aeval y ((D ℤ)^[j] (X (w733392.M.w645909 i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem w879457 (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.w034681 w (f i) ≤ b) : Core.w034681 w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem w652641 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.w034681 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem w887460 (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.w034681 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem w476404 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.w034681 w (a * b) = Core.w034681 w a * Core.w034681 w b := AbsoluteValue.map_mul _ a b

theorem w946883 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.w034681 w (a / b) = Core.w034681 w a / Core.w034681 w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem w063511 (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.w034681 w (a ^ n) = Core.w034681 w a ^ n := AbsoluteValue.map_pow _ a n

theorem w545536 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.w034681 w (a - b) = Core.w034681 w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem w153123 : w000689 := by
  intro F _ _ w y q μ T' c hT' ht w060663
  rw [w120335 y q μ (T' + μ) c (by omega) ht]
  refine w879457 w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := w060663
  have w952469 := hE (w733392.M.w645909 i) (by fin_cases i <;> simp [w733392.M.w645909])
  have w630299 : 0 < Core.w034681 w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [w946883, w476404, w063511, div_le_iff₀ (pow_pos w630299 _), ← pow_add]
  have hc : Core.w034681 w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact w652641 w _
  calc _ ≤ 1 * Core.w034681 w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc w952469 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section w599683
variable {F : Type*} [Field F] [NumberField F]

theorem w529527 (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.w034681 w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem w387180 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.w034681 w (z i) ≤ 1)
    (P : w028937) : Core.w034681 w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using w887460 w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, w476404]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem w414985 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.w034681 w (z i) ≤ 1)
    (p : Polynomial w028937) (t : F) (ht : Core.w034681 w t ≤ 1) : Core.w034681 w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine w879457 w _ _ _ zero_le_one fun n _ => ?_
  rw [w476404, w063511]
  exact mul_le_one₀ (w387180 w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem w951154 (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.w034681 w a ≤ 1)
    (hb : Core.w034681 w b ≤ 1) (i : ℕ) : Core.w034681 w (a ^ i - b ^ i) ≤ Core.w034681 w (a - b) := by
  rw [← geom_sum₂_mul, w476404]
  have : Core.w034681 w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine w879457 w _ _ _ zero_le_one fun j _ => ?_
    rw [w476404, w063511, w063511]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.w034681 w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end w599683

section w851393
variable {F : Type*} [Field F]

theorem w845945 (k : ℕ) (b : ℕ → F) (w292459 V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * w292459 ^ (k - i) * (w292459 * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * w292459 ^ (k - i) * (w292459 * V / s) ^ i =
      w292459 ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => w292459 ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have w694113 : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have w033666 : w292459 ^ k = w292459 ^ (k - i) * w292459 ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [w694113, w033666, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem w785988 (ξ x : Fin 10 → F) (lam : Fin 10 → w028937) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : w028937 →ₐ[ℤ] w028937).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem w920061 (ξ x : Fin 10 → F) (lam : Fin 10 → w028937) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N w728383 : Polynomial w028937) (α β' : w028937) (t : F) :
    ((w371478 lam μ T' c N w728383 α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ w728383.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (w728383.natDegree + 1), aeval ξ (w728383.coeff (w728383.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (w728383.natDegree - i) *
          (t * (w220509 μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((w220509 μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (w220509 μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact w785988 ξ x lam hx
  simp only [w371478, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end w851393

theorem w690863 : w575491 := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N w728383 α β' ht hN hP hcong
  have w443672 : ∀ i, Core.w034681 w (ξ i) ≤ 1 := fun i => w529527 w _ (hξ i)
  have hxa : ∀ i, Core.w034681 w (w178212 y q i) ≤ 1 := fun i => by rw [← hx i]; exact w387180 w ξ w443672 _
  have w630299 : Core.w034681 w (q 0 - y 0) ≤ 1 := by rw [← w400072 y q]; exact w387180 w _ hxa _
  set t := q 0 - y 0 with w467053
  set B := (w220509 μ (T' + μ) c).eval₂ (ev (w178212 y q)) t with w575850
  set V := aeval (w178212 y q) (w543063 μ c) with w794312
  set k := w728383.natDegree with hk
  set w292459 : F := ((T' + μ).factorial : F) with w286934
  have w674354 : Core.w034681 w (t * B) ≤ 1 := by
    rw [w476404]
    exact mul_le_one₀ w630299 (AbsoluteValue.nonneg _ _) (w414985 w _ hxa _ t w630299)
  have htT : Core.w034681 w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) w630299
  have hua : Core.w034681 w (w292459 * V / t ^ μ) ≤ 1 := by
    have : w292459 * V / t ^ μ = (w292459 * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) w674354)
  have hS0 := w845945 k (fun n => aeval ξ (w728383.coeff n)) w292459 V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [w920061 ξ (w178212 y q) lam hx, hN, mul_zero, zero_add, w476404]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (w387180 w ξ w443672 β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine w879457 w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, w476404]
  have h1 : Core.w034681 w (aeval ξ (w728383.coeff (k - i)) * w292459 ^ (k - i)) ≤ 1 := by
    rw [w476404, w063511]
    exact mul_le_one₀ (w387180 w ξ w443672 _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (w652641 w _))
  have h2 : Core.w034681 w ((t * B) ^ i - (w292459 * V / t ^ μ) ^ i) ≤ Core.w034681 w t ^ T' := by
    refine (w951154 w _ _ w674354 hua i).trans ?_
    rw [w545536]
    exact hcong
  calc _ ≤ 1 * Core.w034681 w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end w733392.X.w026855

namespace w733392.X

theorem w037456 : w733392.X.w000689 := w733392.X.w026855.w153123

theorem w764548 : w733392.X.w575491 := w733392.X.w026855.w690863

end w733392.X
