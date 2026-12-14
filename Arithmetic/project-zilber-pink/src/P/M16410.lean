import Mathlib
import P.M55075
import P.M58891
import P.M82337
import P.M49594

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w819004

open MvPolynomial w733392 w733392.M w733392.M.w367814

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def w961495 (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem w874764 (k : ℤ) : w961495 nu k 0 := by simp [w961495]

theorem w778331 {k : ℤ} {x y : K} (hx : w961495 nu k x) (hy : w961495 nu k y) : w961495 nu k (x + y) :=
  nu.map_le_add hx hy

theorem w621548 {k : ℤ} {x : K} (hx : w961495 nu k x) : w961495 nu k (-x) := by
  unfold w961495; rwa [nu.map_neg]

theorem w305260 {k : ℤ} {x y : K} (hx : w961495 nu k x) (hy : w961495 nu k y) : w961495 nu k (x - y) := by
  rw [sub_eq_add_neg]; exact w778331 nu hx (w621548 nu hy)

theorem w058150 {a b : ℤ} {x y : K} (hx : w961495 nu a x) (hy : w961495 nu b y) : w961495 nu (a + b) (x * y) := by
  unfold w961495 at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem w826404 {a b : ℤ} {x : K} (hab : a ≤ b) (hx : w961495 nu b x) : w961495 nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem w479887 {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, w961495 nu k (f i)) :
    w961495 nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem w830022 {a : ℤ} {x : K} (hx : w961495 nu a x) (n : ℕ) : w961495 nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [w961495]
  | succ n ih =>
    rw [pow_succ]
    have := w058150 nu ih hx
    convert this using 2; push_cast; ring

theorem w520859 : w961495 nu 0 (1 : K) := by simp [w961495]

theorem v618500 {k : ℤ} {x y : K} (h : x = y) (hy : w961495 nu k y) : w961495 nu k x := h ▸ hy

end Val

section w820043
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem w030267 (c : ℚ) : w961495 nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, w961495]
  · unfold w961495; rw [hQ c hc]; simp

theorem w849166 {y : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) (p : w550267 ℚ) : w961495 nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact w030267 nu hQ a
  | add p q hp hq => rw [map_add]; exact w778331 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using w058150 nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (w550267 ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem w229828 {y : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) {t : K} (ht : w961495 nu 0 t) (μ : ℕ)
    (u : PowerSeries (w550267 ℚ)) : w961495 nu 0 (ev y t μ u) := by
  refine w479887 nu _ _ 0 fun j _ => ?_
  simpa using w058150 nu (w849166 nu hQ hy _) (by simpa using w830022 nu ht j)

omit hQ in
theorem w265443 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (w550267 ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem w606434 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (w550267 ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem w194685 (y : Fin 5 → K) (t : K) (μ : ℕ) (b : w550267 ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem w131197 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (w550267 ℚ)) (b : w550267 ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem w861201 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (w550267 ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem w142248 {y : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) {t : K} (ht : w961495 nu 0 t)
    (r : Polynomial (w550267 ℚ)) : w961495 nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine w479887 nu _ _ 0 fun j _ => ?_
  simpa using w058150 nu (w849166 nu hQ hy (r.coeff j)) (by simpa using w830022 nu ht j)

theorem w254328 {y : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) {t : K} (ht : w961495 nu 1 t) (μ : ℕ)
    (u v : PowerSeries (w550267 ℚ)) :
    w961495 nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have w846707 : w961495 nu 0 t := w826404 nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (w550267 ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [w861201, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [w861201, w861201, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (w550267 ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (w550267 ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := w058150 nu (w830022 nu ht (μ + 1)) (w142248 nu hQ hy w846707 r)
  refine w826404 nu (le_of_eq ?_) this
  push_cast; ring

end w820043

section w599573

theorem w876800 : ∃ Φ : w550267 ℚ →+* PowerSeries (w550267 ℚ), ∀ b, Φ b = w917679 b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := w733392.G.w729725 (w550267 ℚ) (w550267 ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem w250212 (b c : w550267 ℚ) : w917679 (b + c) = w917679 b + w917679 c := by
  obtain ⟨Φ, hΦ⟩ := w876800; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem w212027 (b c : w550267 ℚ) : w917679 (b * c) = w917679 b * w917679 c := by
  obtain ⟨Φ, hΦ⟩ := w876800; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem w197118 (a : ℚ) : w917679 (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [w917679]
  | succ j =>
    have h0 : D ℚ (C a : w550267 ℚ) = 0 := by
      rw [show (C a : w550267 ℚ) = algebraMap ℚ (w550267 ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [w917679, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem w246346 (j : ℕ) : ∃ c : w550267 ℚ, (D ℚ)^[j] (w575353 ℚ) = c * w575353 ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * w192082 ℚ * (2 * w545725 ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, w481015 ℚ, smul_eq_mul, smul_eq_mul]
    ring

end w599573

section w217070
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem w400176 {y q : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) (hq : ∀ i, w961495 nu 0 (q i)) {t : K}
    (ht : w961495 nu 1 t) (μ : ℕ) (hg : ∀ i, w961495 nu (μ + 1) (ev y t μ (w917679 (X i)) - q i)) (b : w550267 ℚ) :
    w961495 nu (μ + 1) (ev y t μ (w917679 b) - aeval q b) := by
  have w846707 : w961495 nu 0 t := w826404 nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [w197118, w194685, aeval_C, aeval_C, sub_self]; exact w874764 nu _
  | add p r hp hr =>
    rw [w250212, w265443, map_add, add_sub_add_comm]; exact w778331 nu hp hr
  | mul_X p n hp =>
    rw [w212027, map_mul, aeval_X]
    have e : ev y t μ (w917679 p * w917679 (X n)) - aeval q p * q n =
        (ev y t μ (w917679 p * w917679 (X n)) - ev y t μ (w917679 p) * ev y t μ (w917679 (X n))) +
        ev y t μ (w917679 p) * (ev y t μ (w917679 (X n)) - q n) + q n * (ev y t μ (w917679 p) - aeval q p) := by
      ring
    rw [e]
    refine w778331 nu (w778331 nu (w254328 nu hQ hy ht μ _ _) ?_) ?_
    · simpa using w058150 nu (w229828 nu hQ hy w846707 μ (w917679 p)) (hg n)
    · simpa using w058150 nu (hq n) hp

omit hQ in
theorem w140917 (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (w917679 (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : w550267 ℚ) = 1 := w394524 ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : w550267 ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [w917679, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem w002816 {y q : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) (hq : ∀ i, w961495 nu 0 (q i)) {t : K}
    (ht : w961495 nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (w190203 : q 0 = y 0 + t)
    (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), w961495 nu (μ + 1) (ev y t μ (w917679 (X i)) - q i))
    (b : w550267 ℚ) : w961495 nu (μ + 1) (ev y t μ (w917679 b) - aeval q b) := by
  have w846707 : w961495 nu 0 t := w826404 nu (by norm_num) ht
  set e1 := ev y t μ (w917679 (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (w575353 ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [w575353, w545725, w192082]
  have w215382 : ev y t μ (w917679 (w575353 ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := w246346 j
    simp [w917679, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, w932241]
  have step : ∀ q' : Fin 5 → K, (∀ i, w961495 nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      w961495 nu (μ + 1) (e1 - q' 1) → ∀ b : w550267 ℚ, w961495 nu (μ + 1) (ev y t μ (w917679 b) - aeval q' b) := by
    intro q' hq' h0 w687425 h1
    refine w400176 nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [w140917 y t μ hμ, h0, w190203, sub_self]; exact w874764 nu _
    · exact h1
    · show w961495 nu _ (ev y t μ (w917679 (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [w687425 2 (by simp)]
    · show w961495 nu _ (ev y t μ (w917679 (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [w687425 3 (by simp)]
    · show w961495 nu _ (ev y t μ (w917679 (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [w687425 4 (by simp)]
  have w563147 := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using w229828 nu hQ hy w846707 μ (w917679 (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact w874764 nu _) (w575353 ℚ)
  rw [w215382, zero_sub, hr0] at w563147
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at w563147
  have h1 : w961495 nu (μ + 1) (e1 - q 1) := by
    have := w621548 nu (w058150 nu (hq 1) w563147)
    rw [zero_add] at this
    refine v618500 nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end w217070

section w132905
variable {K : Type} [Field K] [CharZero K]

theorem w215837 (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [w769092]

theorem w561056 (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, w505619, w917688, w452125]

theorem w573969 (d : Derivation ℚ K K) (y : Fin 5 → K) (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : w224396 d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [w769092, V, w505619, w917688, w452125, Fin.sum_univ_three]
  · have h := congrArg d w932241
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [w769092, V, w505619, w917688, w452125, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * w932241
  · have := hn 0
    simp only [w645909, w215837, w561056] at this
    simpa using this
  · have := hn 1
    simp only [w645909, w215837, w561056] at this
    simpa using this
  · have := hn 2
    simp only [w645909, w215837, w561056] at this
    simpa using this

theorem w544988 (d : Derivation ℚ K K) (y : Fin 5 → K) (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : w224396 d y n) (b : w550267 ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : w550267 ℚ) = algebraMap ℚ (w550267 ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := w573969 d y w932241 n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem w748073 (d : Derivation ℚ K K) (y : Fin 5 → K) (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : w224396 d y n) (t : K) (μ : ℕ) (u : PowerSeries (w550267 ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (w098693 (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (w098693 (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := w550267 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (w098693 (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (w098693 (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, w544988 d y w932241 n hn]
    simp only [w098693, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := w550267 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ := by
    unfold ev
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hs : ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * (((x : K) + 1) * t ^ x) =
        ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * ((x : K) + 1) * t ^ x :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  unfold ev
  rw [map_sum, Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, ← Finset.mul_sum, hB]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rfl

end w132905

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem w799733 (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (w550267 ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, w265443]

omit hQ in
def v139598 (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (w760293 m k)

theorem w372545 (n : ℕ) : w961495 nu 0 (n : K) := by
  have := w030267 nu hQ n; simpa using this

theorem w180291 {y : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) {t : K} (ht : w961495 nu 0 t) (μ : ℕ)
    (m k : Fin 3) : w961495 nu 0 (v139598 y t μ m k) := w229828 nu hQ hy ht μ _

theorem w902176 {y q : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) (hq : ∀ i, w961495 nu 0 (q i))
    (ht : w961495 nu 1 (q 0 - y 0)) (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      w961495 nu (μ + 1) (ev y (q 0 - y 0) μ (w917679 (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), w961495 nu k f → w961495 nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : w224396 d y n) (hn' : w224396 d q n') (hnb : ∀ k, w961495 nu (-N) (n k))
    (r : Fin 3) :
    w961495 nu (μ - e - N) (∑ m, ((v139598 y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (w645909 r)))) := by
  set t := q 0 - y 0 with w709570
  have w846707 : w961495 nu 0 t := w826404 nu (by norm_num) ht
  have w190203 : q 0 = y 0 + t := by rw [w709570]; ring
  set b : w550267 ℚ := X (w645909 r)
  have hcong := w002816 nu hQ hy hq ht μ hμ w190203 w932241 hrq hg
  have w778853 := hd _ _ (hcong b)
  have w877104 : ∀ f, w961495 nu 0 f → w961495 nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have w468464 := w058150 nu (w877104 _ (hq 0)) (hcong (D ℚ b))
  have w441309 : ∀ k, w961495 nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, w760293 m k * w917679 (V ℚ m b)) -
      ∑ m, v139598 y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine w058150 nu (hnb k) ?_
    rw [w799733, ← Finset.sum_sub_distrib]
    refine w479887 nu _ _ _ fun m _ => ?_
    have e : ev y t μ (w760293 m k * w917679 (V ℚ m b)) - v139598 y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (w760293 m k * w917679 (V ℚ m b)) - ev y t μ (w760293 m k) * ev y t μ (w917679 (V ℚ m b))) +
        v139598 y t μ m k * (ev y t μ (w917679 (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [v139598, Matrix.of_apply]; ring
    rw [e]
    exact w778331 nu (w254328 nu hQ hy ht μ _ _) (by simpa using w058150 nu (w180291 nu hQ hy w846707 μ m k) (hcong _))
  have w104093 : w961495 nu 0 ((μ : K) + 1) := by
    have := w372545 nu hQ (μ + 1); push_cast at this; exact this
  have w803503 : w961495 nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (w917679 b)) * t ^ μ)) :=
    w058150 nu (w877104 _ w846707) (w058150 nu (w058150 nu w104093 (w849166 nu hQ hy _)) (w830022 nu ht μ))
  have w400209 := w748073 d y w932241 n hn t μ (w917679 b)
  have w238992 := w544988 d q hrq n' hn' b
  obtain ⟨w041676, w632523⟩ := w391667 b
  rw [w041676, w632523] at w400209
  have w234943 : ∀ k, w098693 (V ℚ k) (w917679 b) = ∑ m, w760293 m k * w917679 (V ℚ m b) := fun k => w445493 k b
  simp only [w234943] at w400209
  have hdt : d t = d (q 0) - d (y 0) := by rw [w709570, map_sub]
  have key : (∑ m, ((v139598 y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (w917679 b) - aeval q b) - d (q 0) * (ev y t μ (w917679 (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, w760293 m k * w917679 (V ℚ m b)) - ∑ m, v139598 y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (w917679 b)) * t ^ μ) := by
    rw [map_sub, w400209, w238992]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine w778331 nu (w305260 nu (w305260 nu (w826404 nu (by omega) w778853) (w826404 nu (by omega) w468464))
    (w479887 nu _ _ _ fun k _ => w826404 nu (by omega) (w441309 k))) (w826404 nu (by push_cast; omega) w803503)

theorem w185829 {y : Fin 5 → K} (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (w227202 ℚ i j) = w934579 (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at w932241; exact zero_ne_one w932241
  have ha : w733392.a (y 0) = y 1 := by
    rw [w733392.a, eq_comm, eq_div_iff h0]; linear_combination w932241
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination w932241 / 2
  fin_cases i <;> fin_cases j <;> simp [w227202, w934579, w279570, w192082, w234395, w545725, ha, hc]

omit hQ in
theorem w406500 (j : Fin 3) (m k : Fin 3) : w098693 (V ℚ j) (w760293 m k) = 0 := by
  ext i
  simp [w098693, w760293, Derivation.map_smul, w274781]

theorem w510122 {y q : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) (hq : ∀ i, w961495 nu 0 (q i))
    (ht : w961495 nu 1 (q 0 - y 0)) (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      w961495 nu (μ + 1) (ev y (q 0 - y 0) μ (w917679 (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), w961495 nu k f → w961495 nu (k - e) (d f))
    (n : Fin 3 → K) (hn : w224396 d y n) (m k : Fin 3) :
    w961495 nu (μ - e) (d (v139598 y (q 0 - y 0) μ m k) -
      (d (q 0) • (w934579 (q 0) * v139598 y (q 0 - y 0) μ) - d (y 0) • (v139598 y (q 0 - y 0) μ * w934579 (y 0))) m k) := by
  set t := q 0 - y 0 with w709570
  have w846707 : w961495 nu 0 t := w826404 nu (by norm_num) ht
  have w190203 : q 0 = y 0 + t := by rw [w709570]; ring
  have hcong := w002816 nu hQ hy hq ht μ hμ w190203 w932241 hrq hg
  have w877104 : ∀ f, w961495 nu 0 f → w961495 nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := w748073 d y w932241 n hn t μ (w760293 m k)
  have h1f := congrFun (congrFun w812971 m) k
  have w782627 := congrFun (congrFun w534485 m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f w782627
  have w156384 : w098693 (D ℚ) (w760293 m k) = PowerSeries.derivative (R := w550267 ℚ) (w760293 m k) -
      (w760293 * (w227202 ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [w406500] at hE
  have w215382 : ev y t μ 0 = 0 := by simp [ev]
  rw [w156384, w782627] at hE
  simp only [w215382, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((w760293 * (w227202 ℚ).map PowerSeries.C) m k) = (v139598 y t μ * w934579 (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, w265443, Matrix.map_apply, w131197, v139598,
      Matrix.of_apply, w185829 nu hQ w932241]
  have hB : w961495 nu (μ + 1) (ev y t μ (((w227202 ℚ).map w917679 * w760293) m k) - (w934579 (q 0) * v139598 y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, w265443, Matrix.map_apply]
    have hr : ∀ r : Fin 3, w961495 nu (μ + 1) (ev y t μ (w917679 (w227202 ℚ m r) * w760293 r k) -
        w934579 (q 0) m r * v139598 y t μ r k) := by
      intro r
      have e : ev y t μ (w917679 (w227202 ℚ m r) * w760293 r k) - w934579 (q 0) m r * v139598 y t μ r k =
          (ev y t μ (w917679 (w227202 ℚ m r) * w760293 r k) - ev y t μ (w917679 (w227202 ℚ m r)) * ev y t μ (w760293 r k)) +
          v139598 y t μ r k * (ev y t μ (w917679 (w227202 ℚ m r)) - aeval q (w227202 ℚ m r)) := by
        rw [w185829 nu hQ hrq]; simp only [v139598, Matrix.of_apply]; ring
      rw [e]
      exact w778331 nu (w254328 nu hQ hy ht μ _ _)
        (by simpa using w058150 nu (w180291 nu hQ hy w846707 μ r k) (hcong _))
    have e2 : ev y t μ (w917679 (w227202 ℚ m 0) * w760293 0 k) + ev y t μ (w917679 (w227202 ℚ m 1) * w760293 1 k) +
        ev y t μ (w917679 (w227202 ℚ m 2) * w760293 2 k) -
        (w934579 (q 0) m 0 * v139598 y t μ 0 k + w934579 (q 0) m 1 * v139598 y t μ 1 k + w934579 (q 0) m 2 * v139598 y t μ 2 k) =
        (ev y t μ (w917679 (w227202 ℚ m 0) * w760293 0 k) - w934579 (q 0) m 0 * v139598 y t μ 0 k) +
        (ev y t μ (w917679 (w227202 ℚ m 1) * w760293 1 k) - w934579 (q 0) m 1 * v139598 y t μ 1 k) +
        (ev y t μ (w917679 (w227202 ℚ m 2) * w760293 2 k) - w934579 (q 0) m 2 * v139598 y t μ 2 k) := by ring
    rw [e2]
    exact w778331 nu (w778331 nu (hr 0) (hr 1)) (hr 2)
  have w104093 : w961495 nu 0 ((μ : K) + 1) := by
    have := w372545 nu hQ (μ + 1); push_cast at this; exact this
  have w803503 : w961495 nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (w760293 m k)) * t ^ μ)) :=
    w058150 nu (w877104 _ w846707) (w058150 nu (w058150 nu w104093 (w849166 nu hQ hy _)) (w830022 nu ht μ))
  have w468464 := w058150 nu (w877104 _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [w709570, map_sub]
  have key : d (v139598 y t μ m k) - (d (q 0) • (w934579 (q 0) * v139598 y t μ) - d (y 0) • (v139598 y t μ * w934579 (y 0))) m k =
      d (q 0) * (ev y t μ (((w227202 ℚ).map w917679 * w760293) m k) - (w934579 (q 0) * v139598 y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (w760293 m k)) * t ^ μ) := by
    have hP : v139598 y t μ m k = ev y t μ (w760293 m k) := rfl
    rw [hP, hE, w606434, hA, ← w782627, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact w305260 nu (w826404 nu (by omega) w468464) (w826404 nu (by push_cast; omega) w803503)

omit hQ in
theorem w631042 {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, v139598 y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (w760293 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := w518423
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (w760293 0 2)) * t ^ j, ?_, by simp⟩
  simp only [v139598, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (w760293 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (w760293 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [w192082]
  ring

end Core

section w466079
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem w536317 {k L : ℤ} {a x : K} (h : w961495 nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    w961495 nu (k - L) x := by
  unfold w961495 at *
  rw [nu.map_mul] at h
  cases hx : nu x with
  | top => exact le_top
  | coe b =>
    cases hA : nu a with
    | top => rw [hA] at ha; exact absurd ha (by simp)
    | coe c =>
      rw [hx, hA] at h; rw [hA] at ha
      have h1 : k ≤ c + b := by exact_mod_cast h
      have h2 : c ≤ L := by exact_mod_cast ha
      exact_mod_cast (show k - L ≤ b by omega)

omit [CharZero K] in
def w966627 : Subring K where
  carrier := {x | w961495 nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using w058150 nu ha hb
  one_mem' := w520859 nu
  add_mem' := fun ha hb => w778331 nu ha hb
  zero_mem' := w874764 nu 0
  neg_mem' := fun ha => w621548 nu ha

omit [CharZero K] in
theorem w771296 (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, w961495 nu 0 (M i j)) :
    w961495 nu 0 M.det ∧ ∀ i j, w961495 nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (w966627 nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (w966627 nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem w880720 (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, w961495 nu (-A) (M i j)) :
    w961495 nu (-(3 * A)) M.det ∧ ∀ i j, w961495 nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, w961495 nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := w058150 nu (show w961495 nu A (π ^ A) by unfold w961495; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := w771296 nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := w536317 nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := w536317 nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem w571103 {y : Fin 5 → K} (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : w961495 nu 0 (y 1))
    (i j : Fin 3) : w961495 nu 0 (w934579 (y 0) i j) := by
  rw [← w185829 nu hQ w932241]
  have h2 : w961495 nu 0 (2 : K) := by simpa using w372545 nu hQ 2
  have hh : w961495 nu 0 (1 / 2 : K) := by simpa using w030267 nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination w932241 / 2
  have hh' : w961495 nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [w227202, w279570, w192082, w234395, w545725, hc] <;> (first | exact w874764 nu 0 | exact hy1 | exact w621548 nu hh' | exact w621548 nu (w520859 nu) | simpa using w058150 nu h2 hy1)

include hQ in
theorem w423079 {w927159 : Type} [Field w927159] [Algebra w927159 K] (w396367 : Derivation w927159 K K)
    {y q : Fin 5 → K} (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : w961495 nu 0 (y 1)) (w094685 : w961495 nu 0 (q 1)) (hy0 : w961495 nu 0 (y 0)) (w190203 : w961495 nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, w961495 nu 0 (P i j)) (e A w496529 μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), w961495 nu k f → w961495 nu (k - e) (w396367 f))
    (hP : ∀ m k, w961495 nu μ' (w396367 (P m k) - (w396367 (q 0) • (w934579 (q 0) * P) - w396367 (y 0) • (P * w934579 (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, w961495 nu (-A) (m i)) (hmm : ∀ i, w961495 nu w496529 (m' i - (P.mulVec m) i))
    (hK : w496529 ≤ μ' - A) :
    (∀ i, w961495 nu (w496529 - e) (w120220 w396367 (q 0) m' i - (P.mulVec (w120220 w396367 (y 0) m)) i)) ∧
      (∀ i, w961495 nu (-(A + e)) (w120220 w396367 (y 0) m i)) := by
  have w877104 : ∀ f, w961495 nu 0 f → w961495 nu (-e) (w396367 f) := fun f hf => by simpa using hd 0 f hf
  have hB := w571103 nu hQ w932241 hy1
  have hB' := w571103 nu hQ hrq w094685
  constructor
  · intro i
    have key : w120220 w396367 (q 0) m' i - (P.mulVec (w120220 w396367 (y 0) m)) i =
        w396367 (m' i - (P.mulVec m) i) - w396367 (q 0) * ∑ r, w934579 (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (w396367 (P i r) - (w396367 (q 0) • (w934579 (q 0) * P) - w396367 (y 0) • (P * w934579 (y 0))) i r) * m r := by
      simp only [w120220, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine w778331 nu (w305260 nu (hd _ _ (hmm i)) ?_) (w479887 nu _ _ _ fun r _ => ?_)
    · have := w058150 nu (w877104 _ w190203) (w479887 nu Finset.univ _ (0 + w496529) fun r _ => w058150 nu (hB' i r) (hmm r))
      exact w826404 nu (by omega) this
    · exact w826404 nu (by omega) (w058150 nu (hP i r) (hm r))
  · intro i
    simp only [w120220]
    refine w305260 nu (w826404 nu (by omega) (hd (-A) _ (hm i))) ?_
    have := w058150 nu (w877104 _ hy0) (w479887 nu Finset.univ _ (0 + -A) fun r _ => w058150 nu (hB i r) (hm r))
    exact w826404 nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (v618500 nu (by simp [Matrix.mulVec, dotProduct]) this)

end w466079

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem w247928 {k : ℤ} {T : ℕ} {t w : K} (h : w961495 nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ w961495 nu 1 w) : k ≤ 2 * T := by
  unfold w961495 at *
  rw [nu.map_mul, nu.map_pow] at h
  cases hwv : nu w with
  | top => exact absurd (hwv ▸ le_top) hw
  | coe c =>
    cases htv : nu t with
    | top => rw [htv] at ht; exact absurd ht (by simp)
    | coe τ =>
      rw [hwv, htv] at h; rw [htv] at ht; rw [hwv] at hw
      have h1 : k ≤ 2 * τ + c := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h
        have h' : k ≤ 2 • τ + c := by exact_mod_cast h
        simpa using h'
      have h2 : τ ≤ T := by exact_mod_cast ht
      have h3 : c < 1 := by
        by_contra hc; push_neg at hc; exact hw (by exact_mod_cast hc)
      omega

include hQ in
theorem w171944 {w927159 : Type} [Field w927159] [Algebra w927159 K] (w396367 : Derivation w927159 K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, w961495 nu 0 (y i)) (hq : ∀ i, w961495 nu 0 (q i))
    (ht : w961495 nu 1 (q 0 - y 0)) (w932241 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      w961495 nu (μ + 1) (ev y (q 0 - y 0) μ (w917679 (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑w396367) (e N L T w809977 w625915 : ℕ)
    (hd : ∀ (k : ℤ) (f : K), w961495 nu k f → w961495 nu (k - e) (d f))
    (w516297 : ∀ (k : ℤ) (f : K), w961495 nu k f → w961495 nu (k - e) (dl f))
    (n n' w110838 : Fin 3 → K) (hn : w224396 d y n) (hn' : w224396 d q n') (hnl : w224396 dl y w110838)
    (hnb : ∀ k, w961495 nu (-N) (n k)) (hL : nu (aeval q (v601280 ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (w090100 : (w268184 w396367 (y 0) n).det ≠ 0) (w909556 : nu (w268184 w396367 (y 0) n).det ≤ (w809977 : WithTop ℤ))
    (w799057 : ∀ r, ((w268184 w396367 (y 0) n).det • w120220 w396367 (q 0) (w120220 w396367 (q 0) (w120220 w396367 (q 0) n')) -
        (w268184 w396367 (q 0) n').mulVec ((w268184 w396367 (y 0) n).adjugate.mulVec
          (w120220 w396367 (y 0) (w120220 w396367 (y 0) (w120220 w396367 (y 0) n))))) r ≠ 0 →
        nu (((w268184 w396367 (y 0) n).det • w120220 w396367 (q 0) (w120220 w396367 (q 0) (w120220 w396367 (q 0) n')) -
        (w268184 w396367 (q 0) n').mulVec ((w268184 w396367 (y 0) n).adjugate.mulVec
          (w120220 w396367 (y 0) (w120220 w396367 (y 0) (w120220 w396367 (y 0) n))))) r) ≤ (w625915 : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map w396367 = w396367 (q 0) • (w934579 (q 0) * Ψ) - w396367 (y 0) • (Ψ * w934579 (y 0)) → Ψ 0 2 = 0)
    (w619423 : 2 * T + w809977 + w625915 + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with w709570
  have w846707 : w961495 nu 0 t := w826404 nu (by norm_num) ht
  set P := v139598 y t μ with w799076
  have hP0 : ∀ i j, w961495 nu 0 (P i j) := w180291 nu hQ hy w846707 μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (w645909 r))) with w591657
  have w547309 : ∀ i j, w961495 nu 0 (W i j) := fun i j => w849166 nu hQ hq _
  have w470025 : W.det = 24 * aeval q (v601280 ℚ) := by
    have w939007 : W = (aeval q).toRingHom.mapMatrix (w374157 ℚ) := by ext i j; rfl
    rw [w939007, ← RingHom.map_det, w473179 ℚ]; simp
  have w144036 : nu W.det ≤ (L : WithTop ℤ) := by
    rw [w470025, nu.map_mul]
    have w777271 : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [w777271, zero_add]; exact hL
  have h1 := w902176 nu hQ hy hq ht w932241 hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, w961495 nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have w573381 : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : w961495 nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [w573381]
      exact w479887 nu _ _ _ fun r _ =>
        w826404 nu (by omega) (w058150 nu (h1 r) ((w771296 nu W w547309).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := w621548 nu (w536317 nu hs w144036)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, w961495 nu ((μ : ℤ) - e)
      (w396367 (P m k) - (w396367 (q 0) • (w934579 (q 0) * P) - w396367 (y 0) • (P * w934579 (y 0))) m k) := by
    intro m k
    have := w510122 nu hQ hy hq ht w932241 hrq μ (by omega) hg dl e (by omega) w516297 w110838 hnl m k
    rw [hdl] at this; exact this
  have w609901 : ∀ (k : ℤ) (f : K), w961495 nu k f → w961495 nu (k - e) (w396367 f) := by rw [← hdl]; exact w516297
  have hy1 := hy 1; have w094685 := hq 1; have hy0 := hy 0; have w190203 := hq 0
  obtain ⟨c1, w747348⟩ := w423079 nu hQ w396367 w932241 hrq hy1 w094685 hy0 w190203 P hP0 e N _ _ (by omega) w609901 hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, w583709⟩ := w423079 nu hQ w396367 w932241 hrq hy1 w094685 hy0 w190203 P hP0 e (N + e) _ _ (by omega) w609901 hP
    _ _ w747348 c1 (by omega)
  obtain ⟨w915672, w462446⟩ := w423079 nu hQ w396367 w932241 hrq hy1 w094685 hy0 w190203 P hP0 e (N + e + e) _ _ (by omega)
    w609901 hP _ _ w583709 c2 (by omega)
  set w536022 := w268184 w396367 (y 0) n
  set w628830 := w268184 w396367 (q 0) n'
  set v := w120220 w396367 (y 0) (w120220 w396367 (y 0) (w120220 w396367 (y 0) n))
  set v' := w120220 w396367 (q 0) (w120220 w396367 (q 0) (w120220 w396367 (q 0) n'))
  set E := w628830 - P * w536022 with hE
  have hPN : ∀ i j, (P * w536022) i j = (P.mulVec (![n, w120220 w396367 (y 0) n, w120220 w396367 (y 0) (w120220 w396367 (y 0) n)] j)) i := by
    intro i j; simp [w536022, w268184, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have w208002 : ∀ i j, w961495 nu (-(A2 : ℕ)) (w536022 i j) := by
    intro i j
    fin_cases j
    · simpa [w536022, w268184] using w826404 nu (by push_cast; omega) (hnb i)
    · simpa [w536022, w268184] using w826404 nu (by push_cast; omega) (w747348 i)
    · simpa [w536022, w268184] using w826404 nu (by push_cast; omega) (w583709 i)
  have w152082 : ∀ i j, w961495 nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [w628830, w268184] using w826404 nu (by omega) (hK0 i)
    · simpa [w628830, w268184] using w826404 nu (by omega) (c1 i)
    · simpa [w628830, w268184] using w826404 nu (by omega) (c2 i)
  obtain ⟨w152692, w066575⟩ := w880720 nu π hπ A2 w536022 w208002
  have w766162 : w536022.det • v' - w628830.mulVec (w536022.adjugate.mulVec v) =
      w536022.det • (v' - P.mulVec v) - E.mulVec (w536022.adjugate.mulVec v) := by
    have hN' : w628830 = E + P * w536022 := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v w536022, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have w993862 : w536022.det • v' = w628830.mulVec (w536022.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra w713276
    have w415612 : w961495 nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((w536022.det • v' - w628830.mulVec (w536022.adjugate.mulVec v)) r) := by
      rw [w766162, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine w305260 nu ?_ ?_
      · exact w826404 nu (by push_cast; omega) (w058150 nu w152692 (w915672 r))
      · simp only [Matrix.mulVec, dotProduct]
        refine w479887 nu _ _ _ fun j _ => ?_
        refine w826404 nu (by push_cast; omega) (w058150 nu (w152082 r j) (w479887 nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => w058150 nu (w066575 j s) (w462446 s)))
    have hle := w799057 r w713276
    have := le_trans w415612 hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ w625915 := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have w199096 := w498473 w927159 K w396367 (y 0) (q 0) n n' w090100 w993862
  have hz := hM2 _ w199096
  have hU : IsUnit w536022.det := isUnit_iff_ne_zero.mpr w090100
  have hPs : w628830 * w536022⁻¹ = E * w536022⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have w192885 : w536022.det * (E * w536022⁻¹) 0 2 = (E * w536022.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ w090100, one_mul]
  have hdP : w961495 nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (w536022.det * P 0 2) := by
    have e1 : w536022.det * P 0 2 = -(E * w536022.adjugate) 0 2 := by
      rw [← w192885]; linear_combination w536022.det * hz
    rw [e1]
    refine w621548 nu ?_
    simp only [Matrix.mul_apply]
    exact w479887 nu _ _ _ fun r _ => by
      exact_mod_cast w058150 nu (w152082 0 r) (w066575 r 2)
  have w106725 := w536317 nu hdP w909556
  obtain ⟨s, hs, w039754⟩ := w631042 (y := y) t μ hμ
  have hs0 : w961495 nu 0 s := by
    rw [w039754]; exact w479887 nu _ _ _ fun j _ => by
      simpa using w058150 nu (w849166 nu hQ hy _) (by simpa using w830022 nu w846707 j)
  have hw : ¬ w961495 nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : w961495 nu 1 (y 1 ^ 2) := by
      have := w305260 nu h (show w961495 nu 1 (t * s) by simpa using w058150 nu ht hs0)
      simpa using this
    have hc : w961495 nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : w961495 nu 0 (2 : K) := by simpa using w372545 nu hQ 2
      simpa using w058150 nu (w058150 nu h2' hy0) (w305260 nu hy0 (w520859 nu))
    have := w058150 nu h2 (w830022 nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * w932241
    rw [h1] at this
    unfold w961495 at this; rw [nu.map_one] at this
    have w754179 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp w754179) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at w106725
  have := w247928 nu w106725 hT hw
  push_cast [A2] at this
  omega

end Final

end

end w733392.M.w819004
