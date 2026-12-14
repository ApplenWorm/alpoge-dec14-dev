module
public import P.M02642
public import P.M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w098394

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {κ m N : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)}

theorem w395716 {c : ℕ} (hc : 10 ≤ c) {sc : w816080} {g : w566519} (hE : w579524 c sc g) {κ m : ℕ} (hκ : 1 ≤ κ)
    (w428159 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ)) :
    (m : ℝ) / (g.β * sc.T) ^ c ≤ 1 / 4 ∧ 1 ≤ (g.β * sc.T) ^ c ∧
    (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * w176568 (2 * ((m : ℝ) / (g.β * sc.T) ^ c)
      + 2 * sc.τ) sc.T))) ≤ w648824.v670591 sc 5 := by
  set T := sc.T with w954161
  have w879478 : (100 : ℝ) ≤ T := sc.w487912
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  obtain ⟨⟨he, -⟩, -, -, w874779, -⟩ := hE.w654594
  have w236722 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ w857782
  have w195375 : (1 : ℝ) ≤ g.β := w236722.trans w874779
  have w813904 : T ≤ g.β * T := by nlinarith
  set ρ : ℝ := (g.β * T) ^ c with w782590
  have w957931 : T ^ 10 ≤ ρ := by
    calc T ^ 10 ≤ T ^ c := pow_le_pow_right₀ w857782 hc
      _ ≤ ρ := pow_le_pow_left₀ w404670.le w813904 c
  have w653026 : 1 ≤ ρ := le_trans (one_le_pow₀ w857782) w957931
  have w401770 : 0 < ρ := by linarith
  have hrp : T ^ (1 / 2000 : ℝ) ≤ T := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one T
  have hm1 : (m : ℝ) + 1 ≤ T ^ (1 / 2000 : ℝ) := by
    have : (m : ℝ) + 1 ≤ (κ : ℝ) * (m + 1) := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      nlinarith
    linarith
  have w459353 : (m : ℝ) ≤ T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w102513 : (m : ℝ) / ρ ≤ (T ^ 9)⁻¹ := by
    rw [div_le_iff₀ w401770]
    calc (m : ℝ) ≤ T := w459353
      _ = (T ^ 9)⁻¹ * T ^ 10 := by
        rw [show T ^ 10 = T ^ 9 * T by ring, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 9 w404670.ne'), one_mul]
      _ ≤ (T ^ 9)⁻¹ * ρ := by gcongr
  have w441838 : (T ^ 9)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ T ^ 9 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
    simpa using this
  refine ⟨w102513.trans w441838, w653026, ?_⟩
  set t : ℝ := 2 * ((m : ℝ) / ρ) + 2 * sc.τ with w709570
  have w551961 : 0 < sc.τ := sc.w282656
  have he0 : 0 < sc.e := sc.w126749
  have w251178 : sc.e ≤ 1 / T := sc.w174030
  have w205199 : sc.τ ≤ (T ^ 8)⁻¹ := by
    have h1 : sc.τ ≤ (sc.e / T) ^ 4 := sc.w840497
    have h2 : sc.e / T ≤ (T ^ 2)⁻¹ := by
      rw [div_le_iff₀ w404670]
      calc sc.e ≤ 1 / T := w251178
        _ = (T ^ 2)⁻¹ * T := by field_simp
    calc sc.τ ≤ (sc.e / T) ^ 4 := h1
      _ ≤ ((T ^ 2)⁻¹) ^ 4 := by gcongr
      _ = (T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have w494728 : (T ^ 9)⁻¹ ≤ (T ^ 8)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ w857782 (by norm_num)
  have w846707 : 0 ≤ t := by positivity
  have ht : t ≤ 4 * (T ^ 8)⁻¹ := by
    have : (m : ℝ) / ρ ≤ (T ^ 8)⁻¹ := w102513.trans w494728
    linarith
  have w176827 : 4 * (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have : (8 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
    have w376869 : (T ^ 8)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    linarith
  have hsq : √t ≤ 2 * (T ^ 4)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t ≤ 4 * (T ^ 8)⁻¹ := ht
      _ = (2 * (T ^ 4)⁻¹) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul]; norm_num
  have w427748 : Real.binEntropy t ≤ 6 * (T ^ 4)⁻¹ := by
    have := w116633 w846707 (ht.trans w176827)
    linarith
  have htT : t * T ≤ 4 * (T ^ 4)⁻¹ := by
    calc t * T ≤ 4 * (T ^ 8)⁻¹ * T := by gcongr
      _ = 4 * (T ^ 4)⁻¹ * (T ^ 3)⁻¹ := by
        rw [show T ^ 8 = T ^ 4 * T ^ 3 * T by ring]
        field_simp
      _ ≤ 4 * (T ^ 4)⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
      _ = 4 * (T ^ 4)⁻¹ := by ring
  have w472331 : w176568 t T ≤ 4 * (T ^ 2)⁻¹ := by
    unfold w176568
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.binEntropy t + t * T ≤ 10 * (T ^ 4)⁻¹ := by linarith
      _ ≤ (4 * (T ^ 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, ← pow_mul]
        have : (0 : ℝ) ≤ (T ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg w404670.le 4)
        norm_num
        linarith
  have w500233 : sc.e ≤ (T ^ 2)⁻¹ := by
    calc sc.e ≤ (T ^ c)⁻¹ := he
      _ ≤ (T ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ w857782 (by omega)
  have w220495 : 50 * sc.e + (20 * sc.e + 20 * w176568 t T) ≤ 150 * (T ^ 2)⁻¹ := by linarith
  have w725415 : (m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    push_cast
    have h2 : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
      rw [← Real.rpow_add w404670]; norm_num
    rw [h2]
    have w542088 : (m : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by linarith
    exact mul_le_mul w542088 w428159 (by positivity) (by positivity)
  have hfin : T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    rw [← w954161]
    have hA : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have hB : T ^ ((1 / 3 : ℝ) ^ 5) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w117673 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add w404670]; norm_num
    have hneg : T ^ (-((1 / 3 : ℝ) ^ 5)) = (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := Real.rpow_neg w404670.le _
    rw [hneg]
    have hpos : 0 < T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos w404670 _
    have hX : 0 < T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) :=
      mul_pos (Real.rpow_pos_of_pos w404670 _) (mul_pos (by norm_num) (inv_pos.2 (pow_pos w404670 2)))
    have w063933 : (150 : ℝ) ≤ T :=
      le_trans (by norm_num : (150 : ℝ) ≤ 10 ^ 3)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 5000)).trans hE.w350050.1)
    rw [show (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ = 1 / T ^ ((1 / 3 : ℝ) ^ 5) from (one_div _).symm, le_div_iff₀ hpos]
    have hc0 : (0 : ℝ) ≤ 150 * (T ^ 2)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg T))
    calc T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ ((1 / 3 : ℝ) ^ 5)
        ≤ T ^ (1 / 2 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = 150 * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * (T ^ 2)⁻¹ := by ring
      _ = 150 / T := by rw [w117673]; field_simp
      _ ≤ 1 := by rw [div_le_one w404670]; exact w063933
  calc (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * w176568 t T)))
      = ((m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ)) * (50 * sc.e + (20 * sc.e + 20 * w176568 t T)) := by ring
    _ ≤ T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) := by
      have w029106 : 0 ≤ w176568 t T := Real.sqrt_nonneg _
      apply mul_le_mul w725415 w220495 (by linarith) (Real.rpow_nonneg w404670.le _)
    _ ≤ w648824.v670591 sc 5 := hfin

section w775258

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem w421599 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (w512847 : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |w786356 a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have w221876 : 0 ≤ R := (abs_nonneg _).trans (w512847 0)
  have w220495 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (w512847 j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : w786356 a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [w786356, w846005, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => w220495 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem w974663 {sc : w816080} (hT : w648824.w841544 sc) [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) {w223642 : ℝ}
    (hR1 : 1 ≤ w223642) (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642)
    (w428159 : (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ sc.T ^ (1 / 2000 : ℝ))
    (v : v617641) (w573381 : v = some (-1) ∨ v = some (-2) ∨ v = none) (i' : ℕ) :
    ((Finset.univ.image fun x : w799124 𝓔 N => w694338 v i' (w877402 𝓔 N x)).card : ℝ) ≤ Real.exp sc.T := by
  classical
  set R : ℕ := ⌈w223642⌉₊ with w726349
  set B : ℕ := (m + 1) * 4 ^ m * R with w332491
  have w512847 : ∀ x α, |w877402 𝓔 N x α| ≤ (R : ℤ) := by
    intro x α
    have h1 := w279686 x α
    have h2 : w223642 ≤ (R : ℝ) := Nat.le_ceil _
    have : ((|w877402 𝓔 N x α| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have w023342 : ∀ x p, |w694338 v i' (w877402 𝓔 N x) p| ≤ (B : ℤ) := by
    intro x p
    have w221876 : (0 : ℤ) ≤ R := by positivity
    have hB1 : (R : ℤ) ≤ B := by
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by
        have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      push_cast [w332491]
      nlinarith
    rcases w573381 with rfl | rfl | rfl
    · simp only [w694338, v070966]
      have := w421599 (m := m) (-1) (by norm_num) (fun l => w877402 𝓔 N x (p.1, l)) R
        (fun j => w512847 x _) p.2
      push_cast [w332491]; exact this
    · simp only [w694338, v070966]
      have := w421599 (m := m) (-2) (by norm_num) (fun l => w877402 𝓔 N x (p.1, l)) R
        (fun j => w512847 x _) p.2
      push_cast [w332491]; exact this
    · simp only [w694338, v070966, Function.comp]
      exact (w512847 x _).trans hB1
  set w806956 := Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i'}
  have hsub : (Finset.univ.image fun x : w799124 𝓔 N => w694338 v i' (w877402 𝓔 N x)) ⊆
      Fintype.piFinset fun _ : w806956 => Finset.Icc (-(B : ℤ)) B := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_Icc.2 (abs_le.1 (w023342 x p))
  have w623329 : Fintype.card w806956 ≤ κ * (m + 1) := by
    simp only [w806956, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : (Finset.univ.image fun x : w799124 𝓔 N => w694338 v i' (w877402 𝓔 N x)).card ≤
      (2 * B + 1) ^ Fintype.card w806956 := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  set T := sc.T with w954161
  have w879478 : (100 : ℝ) ≤ T := sc.w487912
  have w404670 : (0 : ℝ) < T := by linarith
  have w823810 : 0 ≤ Real.log w223642 := Real.log_nonneg hR1
  have hy0 : (0 : ℝ) < 2 * B + 1 := by positivity
  have w551013 : (R : ℝ) ≤ 2 * w223642 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ w223642)
    linarith
  have w820559 : (1 : ℝ) ≤ R := by
    have : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil w223642; rw [← w726349, h0] at this; push_cast at this; linarith)
    exact_mod_cast this
  have w289965 : Real.log (2 * B + 1) ≤ 5 * (m + 1) * (1 + Real.log w223642) := by
    have hy : (2 * (B : ℝ) + 1) ≤ 6 * ((m + 1) * (4 ^ m * w223642)) := by
      have hB : (B : ℝ) = (m + 1) * 4 ^ m * R := by push_cast [w332491]; ring
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [hB]
      have w728137 : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (m + 1) * (4 ^ m * w223642) := by positivity
    have w911673 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    have hm : Real.log (m + 1) ≤ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (2 * B + 1) ≤ Real.log (6 * ((m + 1) * (4 ^ m * w223642))) :=
          Real.log_le_log hy0 hy
      _ = Real.log 6 + (Real.log (m + 1) + (m * Real.log 4 + Real.log w223642)) := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ 5 + (m + (3 * m + Real.log w223642)) := by nlinarith
      _ ≤ 5 * (m + 1) * (1 + Real.log w223642) := by nlinarith
  have hn : (Fintype.card w806956 : ℝ) ≤ κ * (m + 1) := by exact_mod_cast w623329
  have w354342 : ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card w806956 = Real.exp (Fintype.card w806956 * Real.log (2 * B + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  calc ((Finset.univ.image fun x : w799124 𝓔 N => w694338 v i' (w877402 𝓔 N x)).card : ℝ)
      ≤ ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card w806956 := by exact_mod_cast hcard
    _ = Real.exp (Fintype.card w806956 * Real.log (2 * B + 1)) := w354342
    _ ≤ Real.exp T := by
      apply Real.exp_le_exp.2
      have w632419 : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
      rcases Nat.eq_zero_or_pos κ with w336326 | w336326
      · have : Fintype.card w806956 = 0 := Nat.eq_zero_of_le_zero (by simpa [w336326] using w623329)
        rw [this]; simp; linarith
      · have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast w336326
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have w966046 : (0 : ℝ) ≤ κ * (m + 1) * (1 + Real.log w223642) := by positivity
        have hm1 : (m : ℝ) + 1 ≤ T ^ (1   / 2000 : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ κ *     (m + 1) * (1 + Real.log w223642) := by
            have h2 : (m : ℝ) + 1 ≤ κ     * (m + 1) := by nlinarith
            have h3 : (κ : ℝ) * (m + 1)   ≤ κ * (m + 1) * (1 + Real.log w223642) := by
              have : (0 : ℝ) ≤ κ * (m     + 1) := by positivity
              nlinarith
            linarith
          linarith
        have w117673 : T ^ (1 / 2 : ℝ) *  T ^ (1 / 2 : ℝ) = T := by
          rw [← Real.rpow_add w404670]; norm_num
        have w737972 : T ^ (1 / 4 : ℝ)    * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add w404670]; norm_num
        have hA : T ^ (1 / 2000 : ℝ) ≤    T ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h5 : (5 : ℝ) ≤ T ^ (1 / 2    : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) w404670.le]; linarith
        have hp0 : 0 ≤ T ^ (1 / 2000 :    ℝ) := Real.rpow_nonneg w404670.le _
        have w190203 : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg w404670.le _
        have w767044 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg w404670.le _
        have w728137 : ((m : ℝ) + 1) * (κ * (m + 1) * (1 + Real.log w223642)) ≤
            T ^ (1 / 2000 : ℝ) * T ^ (1   / 2000 : ℝ) := mul_le_mul hm1 w428159 w966046 hp0
        have w836655 : T ^ (1 / 2000 :    ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul hA hA hp0 w190203
        calc (Fintype.card w806956 : ℝ) * Real.log (2 * B + 1)
            ≤ (κ * (m + 1)) * (5 * (m     + 1) * (1 + Real.log w223642)) :=
              mul_le_mul hn w289965 w632419 (by positivity)
          _ = 5 * (((m : ℝ) + 1) * (κ     * (m + 1) * (1 + Real.log w223642))) := by ring
          _ ≤ 5 * T ^ (1 / 2 : ℝ) := by   rw [← w737972]; linarith
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1    / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 w767044
          _ = T := w117673

end w775258

end w920300.w098394
