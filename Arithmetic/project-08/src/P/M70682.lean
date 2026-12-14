module
public import P.M32676
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace w387988.w897473

open Polynomial

variable {k : Type} [Field k]

private def w286335 (b : ℕ → k) : k[X] →ₗ[k] k := Polynomial.lsum fun n => b n • LinearMap.id

private theorem w185427 (b : ℕ → k) (c : k) (n : ℕ) :
    w286335 b (C c * X ^ n) = c * b n := by
  rw [C_mul_X_pow_eq_monomial]
  simp [w286335, mul_comm]

private theorem w431693 (b : ℕ → k) (n : ℕ) : w286335 b (X ^ n) = b n := by
  simpa using w185427 b 1 n

private def w412608 (b : ℕ → k) (D : ℕ) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j => b (i + j)

private def w230746 {D : ℕ} (v : Fin D → k) : k[X] := ∑ i : Fin D, C (v i) * X ^ (i : ℕ)

private theorem w137028 {D : ℕ} (v : Fin D → k) : (w230746 v).degree < D :=
  degree_sum_fin_lt v

private theorem w843347 {D : ℕ} (v : Fin D → k) (i : Fin D) :
    (w230746 v).coeff i = v i := by
  classical
  simp only [w230746, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hj
  · simp

private theorem w391881 {m : ℕ} {r : k[X]} (hr : r.degree < m) :
    w230746 (fun i : Fin m => r.coeff i) = r := by
  ext n
  by_cases hn : n < m
  · exact w843347 (fun i : Fin m => r.coeff i) ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.mp hn))]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (w137028 _) (by exact_mod_cast not_lt.mp hn))

private theorem w169258 (b : ℕ → k) {D : ℕ} (v : Fin D → k) (j : Fin D) :
    (w412608 b D).mulVec v j = w286335 b (w230746 v * X ^ (j : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, w412608, Matrix.of_apply, w230746, Finset.sum_mul,
    map_sum, mul_assoc, ← pow_add, w185427]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, add_comm]

private theorem w094575 {b : ℕ → k} {D : ℕ} (h : (w412608 b D).det = 0) :
    ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, w286335 b (v * X ^ j) = 0 := by
  classical
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨w230746 w, fun h0 => hw0 ?_, w137028 w, fun j hj => ?_⟩
  · funext i
    simpa [w843347] using congrArg (fun p => p.coeff i) h0
  · have := congrFun hw ⟨j, hj⟩
    rwa [w169258] at this

private theorem w570528 {b : ℕ → k} {m : ℕ} (h : (w412608 b m).det ≠ 0)
    {r : k[X]} (hr : r.degree < m) (hz : ∀ j < m, w286335 b (r * X ^ j) = 0) : r = 0 := by
  classical
  by_contra hr0
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin m => r.coeff i, fun h0 => hr0 ?_, ?_⟩)
  · rw [← w391881 hr, h0]
    simp [w230746]
  · funext j
    rw [w169258, w391881 hr]
    exact hz j j.2

private theorem w153105 {b : ℕ → k} {m : ℕ} (h : (w412608 b m).det ≠ 0) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = m ∧ ∀ j < m, w286335 b (g * X ^ j) = 0 := by
  classical
  set H := w412608 b m
  set w : Fin m → k := fun j => -b (m + j)
  have hc : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  refine ⟨X ^ m + w230746 (H⁻¹.mulVec w), monic_X_pow_add (w137028 _), ?_,
    fun j hj => ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact w137028 _),
      natDegree_X_pow]
  · have := congrFun hc ⟨j, hj⟩
    rw [w169258] at this
    rw [add_mul, map_add, this, ← pow_add, w431693]
    simp [w]

private theorem w229394 (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n ≤ h.natDegree, ψ (X ^ n) = 0) : ψ h = 0 := by
  rw [as_sum_range_C_mul_X_pow h, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [C_mul', map_smul, hψ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_zero]

private theorem w219285 (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n < h.natDegree, ψ (X ^ n) = 0) :
    ψ h = h.leadingCoeff * ψ (X ^ h.natDegree) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, C_mul', map_smul, smul_eq_mul]
  · rfl
  · intro n hn
    rw [C_mul', map_smul, hψ n (Finset.mem_range.mp hn), smul_zero]

private theorem w013576 {b : ℕ → k} {m N : ℕ} {g : k[X]} (hg : g.Monic)
    (hgm : g.natDegree = m)
    (hm : ∀ r : k[X], r.degree < m → (∀ j < m, w286335 b (r * X ^ j) = 0) → r = 0)
    (w523213 : ∀ D, m < D → D ≤ N →
      ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, w286335 b (v * X ^ j) = 0)
    (w800715 : ∀ j < m, w286335 b (g * X ^ j) = 0) : ∀ j < N, w286335 b (g * X ^ j) = 0 := by
  classical
  by_contra hne'
  have w713276 : ∃ j, j < N ∧ w286335 b (g * X ^ j) ≠ 0 := by
    push Not at hne'
    exact hne'
  set p := Nat.find w713276
  have w237598 : p < N := (Nat.find_spec w713276).1
  have hp : w286335 b (g * X ^ p) ≠ 0 := (Nat.find_spec w713276).2
  have hbelow : ∀ n < p, w286335 b (g * X ^ n) = 0 := fun n hn => by
    have := Nat.find_min w713276 hn
    push Not at this
    exact this (by omega)
  have hmp : m ≤ p := by
    by_contra hlt
    exact hp (w800715 p (not_le.mp hlt))
  obtain ⟨v, w961853, w889214, w573381⟩ := w523213 (p + 1) (by omega) (by omega)
  set ψ : k[X] →ₗ[k] k := (w286335 b).comp (LinearMap.mulLeft k g)
  have hψ : ∀ h, ψ h = w286335 b (g * h) := fun h => rfl
  have w727592 : ∀ n < p, ψ (X ^ n) = 0 := fun n hn => by rw [hψ]; exact hbelow n hn
  have w495187 : v.natDegree ≤ p :=
    Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt w961853).mpr (by exact_mod_cast w889214))
  have w838942 : v %ₘ g + g * (v /ₘ g) = v := modByMonic_add_div v g
  have hq : (v /ₘ g).natDegree ≤ p - m := by
    rw [natDegree_divByMonic v hg, hgm]
    omega
  have hr : v %ₘ g = 0 := by
    refine hm _ ?_ fun j hj => ?_
    · have := degree_modByMonic_lt v hg
      rwa [degree_eq_natDegree hg.ne_zero, hgm] at this
    · have h1 := w573381 j (by omega)
      have h2 : ψ (v /ₘ g * X ^ j) = 0 := by
        refine w229394 ψ _ fun n hn => w727592 n ?_
        have := (natDegree_mul_le (p := v /ₘ g) (q := X ^ j)).trans
          (add_le_add hq (natDegree_X_pow_le j))
        omega
      rw [hψ] at h2
      rw [← w838942, add_mul, map_add, mul_assoc, h2, add_zero] at h1
      exact h1
  have w190203 : v /ₘ g ≠ 0 := by
    intro h0
    apply w961853
    rw [← w838942, hr, h0, mul_zero, add_zero]
  set s := (v /ₘ g).natDegree
  have w795580 : (v /ₘ g * X ^ (p - s)).natDegree = p := by
    rw [natDegree_mul_X_pow (p - s) w190203]
    omega
  have h1 := w573381 (p - s) (by omega)
  rw [← w838942, hr, zero_add, mul_assoc, ← hψ,
    w219285 ψ _ fun n hn => w727592 n (w795580 ▸ hn), w795580, leadingCoeff_mul_X_pow, hψ] at h1
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr w190203) hp h1

private theorem w812687 (b : ℕ → k) (g : k[X]) (j : ℕ) :
    w286335 b (g * X ^ j) = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * b (i + j) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← pow_add, w185427]

private theorem w990500 (b : ℕ → k) (g : k[X]) (j : ℕ) :
    PowerSeries.coeff (g.natDegree + j) ((g.reverse : PowerSeries k) * PowerSeries.mk b) =
      w286335 b (g * X ^ j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, w812687]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset
    (Finset.range_subset_range.mpr (by omega : g.natDegree + 1 ≤ g.natDegree + j + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [coeff_reverse, revAt_le (by omega)]
    congr 2 <;> omega
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le g)
      (by simpa using hi)), zero_mul]

theorem w189778 : w953679 := by
  intro k _ f D₀ D₁ hD w557112
  classical
  set b : ℕ → k := fun n => PowerSeries.coeff (n + 1) f
  set m := Nat.findGreatest (fun D => (w412608 b D).det ≠ 0) D₀
  have hm : (w412608 b m).det ≠ 0 :=
    Nat.findGreatest_spec (P := fun D => (w412608 b D).det ≠ 0) (Nat.zero_le _) (by simp)
  have w413249 : m ≤ D₀ := Nat.findGreatest_le D₀
  have w523213 : ∀ D, m < D → D ≤ D₁ → (w412608 b D).det = 0 := fun D hD' w731726 => by
    by_cases h : D ≤ D₀
    · exact not_not.mp (Nat.findGreatest_is_greatest hD' h)
    · exact w557112 D (by omega) w731726
  obtain ⟨g, hg, hgm, w800715⟩ := w153105 hm
  have w264725 := w013576 hg hgm (fun r hr hz => w570528 hm hr hz)
    (fun D hD' w731726 => w094575 (w523213 D hD' w731726)) w800715
  set B := PowerSeries.mk b
  set Q := g.reverse
  have w382668 : Q.natDegree ≤ m := hgm ▸ reverse_natDegree_le g
  have w062960 : f = ((C (PowerSeries.coeff 0 f) : k[X]) : PowerSeries k) + PowerSeries.X * B := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n => simp [PowerSeries.coeff_succ_X_mul, B, b]
  set T := PowerSeries.trunc m ((Q : PowerSeries k) * B)
  have hT : T.natDegree < m ∨ T = 0 := by
    by_cases w404670 : T = 0
    · exact Or.inr w404670
    · left
      exact (natDegree_lt_iff_degree_lt w404670).mpr (PowerSeries.degree_trunc_lt _ _)
  generalize PowerSeries.coeff 0 f = c₀ at w062960 ⊢
  refine ⟨C c₀ * Q + X * T, Q, ?_, ?_, w382668.trans w413249, ?_⟩
  · rw [coeff_zero_reverse, hg.leadingCoeff]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (w382668.trans w413249)
    · rcases hT with hT | hT
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_le (R := k)
        omega
      · simp [hT]
  · rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have key : (Q : PowerSeries k) * f - ((C c₀ * Q + X * T : k[X]) : PowerSeries k) =
        PowerSeries.X * ((Q : PowerSeries k) * B - (T : PowerSeries k)) := by
      rw [w062960]
      push_cast
      ring
    rw [key]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hnm
      · exact sub_self _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hnm)
        rw [← hgm, w990500, w264725 j (by omega), sub_zero]

end w387988.w897473
