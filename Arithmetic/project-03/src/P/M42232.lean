module
public import P.M13269
public import P.M48751

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

namespace w873870

theorem w797177 {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases w573381 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) w573381
      · simp [Finsupp.notMem_support_iff.mp w573381]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ card ι := by simp

theorem w259950 {ι : Type} [Fintype ι] {D : ℕ} {t : ℝ} (P : MvPolynomial ι ℤ)
    (hD : P.totalDegree ≤ D) (ht : ∀ e, w439130.v023688 (P.coeff e) ≤ t) :
    (w526300 P : ℝ) ≤ (((D + 1) ^ card ι : ℕ) : ℝ) * Real.exp t := by
  have hc : ∀ e, (((P.coeff e).natAbs : ℕ) : ℝ) ≤ Real.exp t := by
    intro e
    have h1 : (((P.coeff e).natAbs : ℕ) : ℝ) ≤ max 1 |((P.coeff e : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact le_max_right _ _
    refine h1.trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact Real.exp_le_exp.2 (ht e)
  unfold w526300
  rw [Nat.cast_sum]
  calc (∑ e ∈ P.support, (((P.coeff e).natAbs : ℕ) : ℝ)) ≤ ∑ _e ∈ P.support, Real.exp t :=
        Finset.sum_le_sum fun e _ => hc e
    _ = (P.support.card : ℝ) * Real.exp t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast w797177 P hD

theorem w052033 {c : ℤ} {Y S : ℕ} (hY : 1 ≤ Y) (hc : c.natAbs ≤ Y ^ S) :
    w439130.v023688 c ≤ S * Real.log Y := by
  unfold w439130.v023688
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le
  · exact one_le_pow₀ (by exact_mod_cast hY)
  · have h : (((c.natAbs : ℕ) : ℝ)) ≤ ((Y ^ S : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    push_cast at h
    exact h

theorem w590513 (n : ℕ) : Real.log ((size n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
  have h0 : size n + 1 ≤ 2 ^ (2 ^ n + 1) := by
    unfold size; rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ n); omega
  have h1 : (size n : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ n + 1) := by exact_mod_cast h0
  have h2 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  calc Real.log ((size n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 ^ n + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = ((2 ^ n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((2 ^ n + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 2 ^ (n + 1) := by rw [mul_one]; exact_mod_cast h2

theorem w510852 {c : ℤ} {Q : ℕ} {J : ℝ} (hQ : 0 < Q) (h : (Q : ℝ) * w439130.v023688 c ≤ J) :
    w439130.v023688 c ≤ J / Q := by
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  linarith

theorem w714731 {m S X N a n k : ℕ} {J : ℝ} {c : ℤ} (hX : 2 ≤ X) (hS : (0 : ℝ) < S)
    (hk : k ≤ a) (hc : c.natAbs ≤ max X N ^ S)
    (hN : (N : ℝ) ≤ (((size n + 1) ^ k : ℕ) : ℝ) * Real.exp (J / ((2 * (m + 1) * S : ℕ) : ℝ)))
    (w513829 : ((m * S : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2) :
    (m : ℝ) * w439130.v023688 c ≤ J := by
  push_cast at hN w513829
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have w345303 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have w632629 : 0 ≤ J := by
    have : 0 ≤ (m : ℝ) * S * (Real.log X + a * 2 ^ (n + 1)) := by positivity
    linarith
  set t : ℝ := J / (2 * (m + 1) * S) with ht
  have w846707 : 0 ≤ t := by positivity
  set B : ℝ := ((size n : ℝ) + 1) ^ k * Real.exp t with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [(by positivity : (0 : ℝ) ≤ size n)])) (Real.one_le_exp w846707)
  have w948457 : ((max X N : ℕ) : ℝ) ≤ X * B := by
    rw [Nat.cast_max]
    apply max_le <;> nlinarith
  have w766068 : Real.log (max X N : ℕ) ≤ Real.log X + a * 2 ^ (n + 1) + t := by
    have w437185 : (0 : ℝ) < X := by linarith
    have h3 : 0 ≤ Real.log ((size n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ size n)])
    have h1 := w590513 n
    have h2 : (k : ℝ) ≤ a := by exact_mod_cast hk
    calc Real.log (max X N : ℕ) ≤ Real.log (X * B) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < max X N)) w948457
      _ = Real.log X + k * Real.log ((size n : ℝ) + 1) + t := by
          rw [hB, Real.log_mul w437185.ne' (by positivity), Real.log_mul (by positivity)
            (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          ring
      _ ≤ Real.log X + a * 2 ^ (n + 1) + t := by
          have : (k : ℝ) * Real.log ((size n : ℝ) + 1) ≤ a * 2 ^ (n + 1) :=
            mul_le_mul h2 h1 h3 (by positivity)
          linarith
  have w159769 := w052033 (by omega : 1 ≤ max X N) hc
  have w230791 : (m : ℝ) * S * t ≤ J / 2 := by
    rw [ht, show (m : ℝ) * S * (J / (2 * (m + 1) * S)) = m * J / (2 * (m + 1)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (m : ℝ) * w439130.v023688 c ≤ m * (S * Real.log (max X N : ℕ)) :=
        mul_le_mul_of_nonneg_left w159769 hm0
    _ ≤ m * (S * (Real.log X + a * 2 ^ (n + 1) + t)) := by gcongr
    _ = m * S * (Real.log X + a * 2 ^ (n + 1)) + m * S * t := by ring
    _ ≤ J / 2 + J / 2 := add_le_add w513829 w230791
    _ = J := by ring

end w873870

open w873870 in
theorem w504465 : w873870 := by
  intro hR w274997 𝒢 a X L n L' m J β _ y H hs hβ w073567 w452441 hn hX hy hind hH w472424 w107972 w513829
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = size (n + w353121 a 1) := ⟨_, rfl⟩
  rw [← hS] at w472424 w513829
  set X' := max X (w526300 H) with hX'
  have w141196 : 2 ≤ X' := le_max_of_le_left hX
  have w740289 : v721114 X' (size n) H :=
    ⟨w472424.1, (le_max_right _ _).trans (Nat.le_self_pow (w325991 n).ne' _)⟩
  have w286368 : ∀ b, 𝒢.w799124 X' n (y b) := fun b =>
    𝒢.w781718 (by omega) (le_max_left _ _) w452441 (hy b)
  have hg : 𝒢.w799124 X' (n + w353121 a 1) (aeval y H) :=
    (hR ℚ 𝒢 a X' n).2.2.2.1 β y H hs (w073567.trans w452441) w141196 (w039982 hβ) w286368 w740289
  have hg0 : aeval y H ≠ 0 := by
    intro h0
    have w428092 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply hind
      rw [map_zero, MvPolynomial.aeval_map_algebraMap]
      exact h0
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [w428092, map_zero]))
  obtain ⟨hgA, w247319⟩ := w921950 𝒢.z y (fun b => (hy b).1) H
  obtain ⟨p, hp0, hpdeg, hpc, w710571⟩ :=
    w274997 ℚ 𝒢 X' (n + w353121 a 1) (aeval y H) hgA hg0 (w247319.trans w107972) hg.2
  rw [← hS] at hpdeg hpc
  refine ⟨p, hp0, ⟨hpdeg.trans (by rw [hS]; exact w666759 hn), fun e => ?_⟩, w710571⟩
  have w871604 : (0 : ℝ) < S := by rw [hS]; exact_mod_cast w325991 _
  have hQ : 0 < 2 * (m + 1) * S := by rw [hS]; exact Nat.mul_pos (by omega) (w325991 _)
  exact w714731 hX w871604 hβ (hpc e)
    (w259950 H w472424.1 fun e' => w510852 hQ (w472424.2 e')) w513829

end w439130.V.w121505
