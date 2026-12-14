import P.M70372
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

namespace w403962.w486836.w075803

open Height Finset Module

section w877358

variable {K : Type*} [Field K]

theorem w199633 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i : Fin (N + 1) => v (c i)) (Fin.last N)
  simpa [hc] using h

theorem w174326 (v : AbsoluteValue K ℝ) {N : ℕ} (c : ℕ → K) {i : ℕ} (hi : i ≤ N) :
    v (c i) ≤ ⨆ j : Fin (N + 1), v (c j) :=
  le_ciSup (f := fun j : Fin (N + 1) => v (c j)) (Finite.bddAbove_range _) ⟨i, by omega⟩

theorem w967838 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) : α ^ N = -∑ i ∈ range N, c i * α ^ i := by
  rw [sum_range_succ, hc, one_mul] at h
  linear_combination h

theorem w608248 (v : AbsoluteValue K ℝ) {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ 2 * ⨆ i : Fin (N + 1), v (c i) := by
  have hM := w199633 v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    linarith
  rw [max_eq_left hr.le]
  set r := v α
  have hbound : r ^ N ≤ M * ∑ i ∈ range N, r ^ i :=
    calc r ^ N = v (α ^ N) := (v.map_pow α N).symm
      _ = v (∑ i ∈ range N, c i * α ^ i) := by rw [w967838 hc h, v.map_neg]
      _ ≤ ∑ i ∈ range N, v (c i * α ^ i) := v.sum_le _ _
      _ = ∑ i ∈ range N, v (c i) * r ^ i := sum_congr rfl fun i _ => by rw [v.map_mul, v.map_pow]
      _ ≤ ∑ i ∈ range N, M * r ^ i := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (w174326 v c (by simp at hi; omega)) (by positivity)
      _ = M * ∑ i ∈ range N, r ^ i := (mul_sum _ _ _).symm
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  have w969259 : r ^ N * (r - 1) ≤ M * (r ^ N - 1) :=
    calc r ^ N * (r - 1) ≤ (M * ∑ i ∈ range N, r ^ i) * (r - 1) :=
          mul_le_mul_of_nonneg_right hbound (by linarith)
      _ = M * (r ^ N - 1) := by rw [mul_assoc, geom_sum_mul]
  have hlt : r - 1 < M := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hrN.le
    linarith
  linarith

theorem w377412 (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v)
    {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    max (v α) 1 ≤ ⨆ i : Fin (N + 1), v (c i) := by
  have hM := w199633 v hc
  set M := ⨆ i : Fin (N + 1), v (c i)
  rcases le_or_gt (v α) 1 with hr | hr
  · rw [max_eq_right hr]
    exact hM
  rw [max_eq_left hr.le]
  have w432456 := w967838 hc h
  set r := v α
  rcases N with _ | N
  · simp at w432456
  obtain ⟨i, hi, hle⟩ :=
    w573381.finset_image_add_of_nonempty (fun i => c i * α ^ i) (s := range (N + 1)) ⟨0, by simp⟩
  have hi' : i ≤ N := by simp at hi; omega
  have hbound : r ^ (N + 1) ≤ M * r ^ N :=
    calc r ^ (N + 1) = v (α ^ (N + 1)) := (v.map_pow α _).symm
      _ = v (∑ i ∈ range (N + 1), c i * α ^ i) := by rw [w432456, v.map_neg]
      _ ≤ v (c i * α ^ i) := hle
      _ = v (c i) * r ^ i := by rw [v.map_mul, v.map_pow]
      _ ≤ M * r ^ N := mul_le_mul (w174326 v c (by omega))
          (pow_le_pow_right₀ hr.le hi') (by positivity) (by linarith)
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  rw [pow_succ] at hbound
  nlinarith

end w877358

section w262670

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem w063688 (x : K) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      max ((v : AbsoluteValue K ℝ) x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  · exact (AdmissibleAbsValues.hasFiniteMulSupport hx).comp (g := fun t : ℝ => max t 1) (by simp)

theorem w727345 {N : ℕ} {c : ℕ → K} (hc : c N = 1) :
    Function.HasFiniteMulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i) := by
  have heq : (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i : Fin (N + 1), (v : AbsoluteValue K ℝ) (c i)) =
      fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i : Fin (N + 1), max ((v : AbsoluteValue K ℝ) (c i)) 1 := by
    funext v
    have h1 := w199633 (v : AbsoluteValue K ℝ) hc
    exact le_antisymm (ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _)
      (ciSup_le fun i => max_le (w174326 (v : AbsoluteValue K ℝ) c i.is_le) h1)
  rw [heq]
  exact Function.HasFiniteMulSupport.iSup fun i => w063688 (c i)

theorem w307248 {N : ℕ} {c : ℕ → K} (hc : c N = 1) {α : K}
    (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    mulHeight₁ α ≤ 2 ^ totalWeight K * mulHeight (fun e : Fin (N + 1) => c e) := by
  have hb : (fun e : Fin (N + 1) => c e) ≠ 0 := fun h0 => by
    have := congrFun h0 (Fin.last N)
    simp [hc] at this
  rw [mulHeight₁_eq, mulHeight_eq hb]
  have hnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : Fin (N + 1), v (c i) := fun v =>
    zero_le_one.trans (w199633 v hc)
  have w075085 : (Multiset.map (fun v : AbsoluteValue K ℝ => max (v α) 1)
      AdmissibleAbsValues.archAbsVal).prod ≤ 2 ^ totalWeight K *
      (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
        AdmissibleAbsValues.archAbsVal).prod :=
    calc _ ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => 2 * ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => zero_le_one.trans (le_max_right _ _))
            (fun v _ => w608248 v hc h)
      _ = _ := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hnon : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), max ((v : AbsoluteValue K ℝ) α) 1 ≤
      ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1),
          (v : AbsoluteValue K ℝ) (c i) :=
    finprod_le_finprod₀ (w063688 α)
      (fun v => zero_le_one.trans (le_max_right _ _)) (w727345 hc)
      (fun v => w377412 _
        (AdmissibleAbsValues.isNonarchimedean _ v.2) hc h)
  have w728137 : 0 ≤ (Multiset.map (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
      AdmissibleAbsValues.archAbsVal).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hnn v
  calc _ ≤ (2 ^ totalWeight K * (Multiset.map
        (fun v : AbsoluteValue K ℝ => ⨆ i : Fin (N + 1), v (c i))
          AdmissibleAbsValues.archAbsVal).prod) *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i : Fin (N + 1),
            (v : AbsoluteValue K ℝ) (c i) :=
        mul_le_mul w075085 hnon (finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _))
          (mul_nonneg (by positivity) w728137)
    _ = _ := mul_assoc _ _ _

end w262670

theorem w043190 {F : Type*} [Field F] [NumberField F] {N : ℕ} {c : ℕ → F}
    (hc : c N = 1) {α : F} (h : ∑ i ∈ range (N + 1), c i * α ^ i = 0) :
    logHeight₁ α ≤ logHeight (fun e : Fin (N + 1) => c e) + finrank ℚ F * Real.log 2 := by
  have key := w307248 hc h
  rw [NumberField.totalWeight_eq_finrank] at key
  have h1 := one_le_mulHeight₁ α
  have h2 : (0 : ℝ) < 2 ^ finrank ℚ F := by positivity
  have hpos : 0 < mulHeight (fun e : Fin (N + 1) => c e) :=
    pos_of_mul_pos_right (by linarith) h2.le
  rw [logHeight₁_eq_log_mulHeight₁, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight₁ α) ≤ Real.log
        (2 ^ finrank ℚ F * mulHeight (fun e : Fin (N + 1) => c e)) :=
        Real.log_le_log (by linarith) key
    _ = _ := by
        rw [Real.log_mul h2.ne' hpos.ne', Real.log_pow]
        ring

theorem w609700 : w430481 := by
  intro F _ _ p α hp w000881
  have ha : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  set c : ℕ → F := fun i => p.leadingCoeff⁻¹ * p.coeff i
  have hc : c p.natDegree = 1 := by
    simp only [c, Polynomial.coeff_natDegree]
    exact inv_mul_cancel₀ ha
  have hsum : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i = 0 := by
    have : ∑ i ∈ range (p.natDegree + 1), c i * α ^ i =
        p.leadingCoeff⁻¹ * ∑ i ∈ range (p.natDegree + 1), p.coeff i * α ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [c, mul_assoc]
    rw [this, ← Polynomial.eval_eq_sum_range, w000881, mul_zero]
  have w239453 : (p.leadingCoeff⁻¹ • fun e : Fin (p.natDegree + 1) => p.coeff e) =
      fun e : Fin (p.natDegree + 1) => c e := by
    funext e
    simp [c, smul_eq_mul]
  rw [← logHeight_smul_eq_logHeight _ (inv_ne_zero ha), w239453]
  exact w043190 hc hsum

end w403962.w486836.w075803
