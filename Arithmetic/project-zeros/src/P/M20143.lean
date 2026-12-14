module

public import P.M34927

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w325147

section Node

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w575084 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) {o : ℕ} {B : ℚ[X]}
    (hB : v489398 F a w321856 = (Polynomial.X - C (w122235 F a w)) ^ o * B) :
    (∀ o' < o, PowerSeries.coeff o' (w930249 F a w w321856) = 0) ∧
      PowerSeries.coeff o (w930249 F a w w321856) =
        B.eval (w122235 F a w) / (w075613 F).eval (w122235 F a w) ^ (2 * F.w669257) := by
  have w713276 := w932665 F ha hu
  have w307765 : PowerSeries.constantCoeff (shift (w122235 F a w) (w075613 F ^ (2 * F.w669257))) =
      (w075613 F).eval (w122235 F a w) ^ (2 * F.w669257) := by
    rw [w965808, eval_pow]
  have w659561 : IsUnit (shift (w122235 F a w) (w075613 F ^ (2 * F.w669257))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [w307765]; exact (pow_ne_zero _ w713276).isUnit)
  have w759487 : shift (w122235 F a w) (w075613 F ^ (2 * F.w669257)) * w930249 F a w w321856 =
      PowerSeries.X ^ o * shift (w122235 F a w) B := by
    rw [← w717995 F ha hu, hB, map_mul, map_pow, w519043, sub_self, map_zero, zero_add]
  obtain ⟨G, hG⟩ : PowerSeries.X ^ o ∣ w930249 F a w w321856 := w659561.dvd_mul_left.1 ⟨_, w759487⟩
  have h2 : shift (w122235 F a w) (w075613 F ^ (2 * F.w669257)) * G = shift (w122235 F a w) B := by
    rw [hG, mul_left_comm] at w759487
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) w759487
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eq_div_iff (pow_ne_zero _ w713276)]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, w307765, w965808] at h3
    rw [← h3, mul_comm]

theorem w119091 (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter (fun m => F.v111767 c m = F.v111767 c n)).card = n / k := by
  have hk : 0 < k := by have := F.two_le; omega
  have h : ∀ m, F.v111767 c m = F.v111767 c n ↔ m ≡ n [MOD k] := by
    intro m
    simp only [w831772.v111767, Fin.ext_iff]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩
  rw [Finset.filter_congr (fun m _ => h m), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := n) hk n]
  simp

theorem w548264 {a : ℕ} (ha : (a : ℚ) ≠ 0) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (w321856 : Fin (2 * F.w669257) × Fin k → ℚ) (n : ℕ) (q : ℚ[X])
    (hP : v489398 F a w321856 = (∏ m ∈ Finset.range n, F.w900565 a c m) * q) :
    w577833 F a (F.v111767 c n) (n / k) w321856 =
      (∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
          (F.w900565 a c m).eval (w122235 F a (F.v111767 c n))) /
        (w075613 F).eval (w122235 F a (F.v111767 c n)) ^ (2 * F.w669257) * q.eval (w122235 F a (F.v111767 c n)) := by
  have heq : ∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m = F.v111767 c n), F.w900565 a c m =
      (C (a : ℚ) * (Polynomial.X - C (w122235 F a (F.v111767 c n)))) ^ (n / k) := by
    rw [← w119091 F c n, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [w337824 F ha, (Finset.mem_filter.1 hm).2]
  have hB : v489398 F a w321856 = (Polynomial.X - C (w122235 F a (F.v111767 c n))) ^ (n / k) *
      (C ((a : ℚ) ^ (n / k)) * (∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
        F.w900565 a c m) * q) := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m => F.v111767 c m = F.v111767 c n), heq, _root_.mul_pow, C_pow]
    ring
  have h1 := (w575084 F ha (hu _) w321856 hB).2
  rw [w371351 F ha] at h1
  apply mul_left_cancel₀ (pow_ne_zero (n / k) ha)
  rw [h1]
  simp only [eval_mul, eval_C, eval_prod]
  ring

theorem w098292 {q : ℚ[X]} {e : ℕ} (hq : q.natDegree < e) :
    w686271 (fun i : Fin e => q.coeff i) = q := by
  rw [w686271, Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i)]
  conv_rhs => rw [q.as_sum_range' e hq]
  simp [C_mul_X_pow_eq_monomial]

end Node

end w325147

namespace w831772

open w325147

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w985611 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.w669257))) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
            |((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.v111767 c n) v : ℤ) : ℚ)| ^ (-((2 * F.w669257 : ℕ) : ℤ)) ∧
      ∀ (f : Fin (k * (2 * F.w669257) - n) → ℚ) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ),
        (w837720 ℚ F.v139598 * F.v593690 a).mulVec w321856 =
            (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257))).mulVec f →
          (∀ m : Fin (k * (2 * F.w669257)), (m : ℕ) < n → (F.v388986 a c).mulVec w321856 m = 0) ∧
            (F.v388986 a c).mulVec w321856 n = lam * (w781849 (F.w982502 a (F.v111767 c n)) (k * (2 * F.w669257) - n)).mulVec f () := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
      (∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
        ((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℚ)) *
      ∏ v, ((F.u a (F.v111767 c n) v : ℤ) : ℚ) ^ (-((2 * F.w669257 : ℕ) : ℤ)), ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Finset.abs_prod, Finset.abs_prod]
    simp only [abs_zpow]
  intro f w321856 hf
  have hP : v489398 F a w321856 = (∏ m ∈ Finset.range n, F.w900565 a c m) * w686271 f := by
    refine Polynomial.ext fun r => ?_
    by_cases hr : r < k * (2 * F.w669257)
    · have := congrFun hf ⟨r, hr⟩
      rwa [w790514, w968007] at this
    · have h1 := w237644 F a w321856
      have h2 := w842144 (by omega : 1 ≤ k * (2 * F.w669257) - n) f
      have h3 := w877973 F ha' c n
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      exact natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [w384784]
    have w554030 : v489398 F a w321856 = (∏ i ∈ Finset.range (m : ℕ), F.w900565 a c i) *
        (F.w900565 a c (m : ℕ) * ((∏ i ∈ Finset.Ico ((m : ℕ) + 1) n, F.w900565 a c i) * w686271 f)) := by
      rw [hP, ← Finset.prod_range_mul_prod_Ico _ hm.le, Finset.prod_eq_prod_Ico_succ_bot hm]
      ring
    rw [w548264 F ha' hu c w321856 (m : ℕ) _ w554030]
    simp [w425150 F ha']
  · rw [w384784, w548264 F ha' hu c w321856 n _ hP]
    have w167635 : F.w982502 a (F.v111767 c n) =
        ((((a : ℤ) * F.node (F.v111767 c n) + 1 : ℤ) : ℚ), (((a : ℤ) : ℤ) : ℚ)) := rfl
    have hs : ((((a : ℤ) * F.node (F.v111767 c n) + 1 : ℤ) : ℚ)) / (((a : ℤ) : ℤ) : ℚ) =
        w122235 F a (F.v111767 c n) := by
      simp only [w122235]
      push_cast
      field_simp
    rw [w167635, w764392 (by push_cast; exact ha'), hs, w746434 F ha']
    have hU : ∏ v, ((F.u a (F.v111767 c n) v : ℤ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => Int.cast_ne_zero.2 (hu _ v)
    have hcard : ((Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n)).card = n - n / k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (n : ℕ))
        (fun m => F.v111767 c m = F.v111767 c n)
      simp only [← ne_eq] at this
      rw [w119091, Finset.card_range] at this
      omega
    have w149453 : ∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
        (F.w900565 a c m).eval (w122235 F a (F.v111767 c n)) = (a : ℚ) ^ (n - n / k) *
          ∏ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
            ((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℚ) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by rw [w425150 F ha']; push_cast; ring
    have w157548 : ∏ v, ((F.u a (F.v111767 c n) v : ℤ) : ℚ) / (a : ℚ) =
        (∏ v, ((F.u a (F.v111767 c n) v : ℤ) : ℚ)) / (a : ℚ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn : (n : ℕ) < k * (2 * F.w669257) := n.isLt
    have w112801 : (n : ℕ) / k ≤ n := Nat.div_le_self _ _
    have w462571 : (a : ℚ) ^ (2 * (n : ℕ) + 1 - (n : ℕ) / k) =
        (a : ℚ) ^ ((n : ℕ) - (n : ℕ) / k) * ((a : ℚ) ^ k) ^ (2 * F.w669257) /
          (a : ℚ) ^ (k * (2 * F.w669257) - n - 1) := by
      rw [eq_div_iff (pow_ne_zero _ ha'), ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [w149453, w157548, Finset.prod_zpow, w462571, _root_.zpow_neg, _root_.zpow_natCast, Int.cast_natCast, div_pow]
    field_simp

theorem w965160 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.w669257)) (w321856 : Fin (2 * F.w669257) × Fin k → ℚ)
    (h : ∀ m : Fin (k * (2 * F.w669257)), (m : ℕ) < n → (F.v388986 a c).mulVec w321856 m = 0) :
    ∃ f : Fin (k * (2 * F.w669257) - n) → ℚ, (w837720 ℚ F.v139598 * F.v593690 a).mulVec w321856 =
      (w165934 (∏ m ∈ Finset.range n, F.w900565 a c m) (k * (2 * F.w669257) - n) (k * (2 * F.w669257))).mulVec f := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ n' ≤ n, ∃ q : ℚ[X], v489398 F a w321856 = (∏ m ∈ Finset.range n', F.w900565 a c m) * q := by
    intro n' hn'
    induction n' with
    | zero => exact ⟨v489398 F a w321856, by simp⟩
    | succ n' ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have h0 := h ⟨n', by omega⟩ (by simp only; omega)
      rw [w384784, w548264 F ha' hu c w321856 n' q hq] at h0
      have hμ : ∏ m ∈ (Finset.range n').filter (fun m => F.v111767 c m ≠ F.v111767 c n'),
          (F.w900565 a c m).eval (w122235 F a (F.v111767 c n')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm => by
          rw [w425150 F ha']
          exact mul_ne_zero ha' (sub_ne_zero.2 (by exact_mod_cast F.inj.ne (Finset.mem_filter.1 hm).2.symm))
      have w190203 : q.IsRoot (w122235 F a (F.v111767 c n')) := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (div_ne_zero hμ (pow_ne_zero _ (w932665 F ha' (hu _))))
        · exact h1
      have w157548 := mul_divByMonic_eq_iff_isRoot.2 w190203
      refine ⟨C (a : ℚ)⁻¹ * (q /ₘ (Polynomial.X - C (w122235 F a (F.v111767 c n')))), ?_⟩
      rw [Finset.prod_range_succ, hq, w337824 F ha']
      conv_lhs => rw [← w157548]
      rw [show ∀ L d : ℚ[X], L * ((Polynomial.X - C (w122235 F a (F.v111767 c n'))) * d) =
          L * (C (a : ℚ) * (Polynomial.X - C (w122235 F a (F.v111767 c n')))) * (C (a : ℚ)⁻¹ * d) from fun L d => by
        rw [show L * (C (a : ℚ) * (Polynomial.X - C (w122235 F a (F.v111767 c n')))) * (C (a : ℚ)⁻¹ * d) =
          L * ((Polynomial.X - C (w122235 F a (F.v111767 c n'))) * d) * C ((a : ℚ) * (a : ℚ)⁻¹) by rw [C_mul]; ring,
          mul_inv_cancel₀ ha', C_1, mul_one]]
  obtain ⟨q, hq⟩ := key n le_rfl
  by_cases w190203 : q = 0
  · refine ⟨0, funext fun r => ?_⟩
    rw [w790514, hq, w190203, mul_zero, coeff_zero, Matrix.mulVec_zero, Pi.zero_apply]
  · have w795580 : q.natDegree < k * (2 * F.w669257) - n := by
      have h1 := w237644 F a w321856
      rw [hq, natDegree_mul (w322997 F ha' c n) w190203, w877973 F ha' c n] at h1
      omega
    refine ⟨fun i => q.coeff i, funext fun r => ?_⟩
    rw [w790514, w968007, w098292 w795580, hq]

end w831772

end w920300.w403676
