module

public import P.M48366
public import P.M08298
public import P.M40927
public import P.M07429
public import P.M83637
public import P.M24918

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080}

theorem w985539 (hT : w841544 sc) {q : ℕ} [NeZero q] (w679150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) : ∃ ζ : w551197 w sc q a, ζ.tow889322 = J.tow223076.tow889322 ∧ w464626 ζ := by
  obtain ⟨-, -, w904120⟩ := hT
  have w879478 := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sc.T⁻¹ := ⟨_, rfl⟩
  have w846707 : 0 < t := by rw [ht]; positivity
  have w038255 : t ≤ 1 / 100 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) w879478
  have htT : t * sc.T = 1 := by rw [ht, inv_mul_cancel₀ w404670.ne']
  have w313712 : 1 / sc.T = t := by rw [ht, one_div]
  have he : sc.e ≤ t ^ 20 := by
    have h : sc.T ^ (-20 : ℝ) = t ^ 20 := by
      rw [Real.rpow_neg w404670.le, ht, inv_pow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h]; exact w904120
  have w739633 : t ^ 20 ≤ t ^ 2 := pow_le_pow_of_le_one w846707.le (by linarith) (by norm_num)
  have w164070 : t ^ 19 ≤ t ^ 2 := pow_le_pow_of_le_one w846707.le (by linarith) (by norm_num)
  have w251178 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h1 : 100 * sc.e * sc.T ≤ 100 * t ^ 20 * sc.T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) w404670.le
    have h2 : 100 * t ^ 20 * sc.T = 100 * t ^ 19 := by
      rw [show 100 * t ^ 20 * sc.T = 100 * t ^ 19 * (t * sc.T) by ring, htT, mul_one]
    rw [w313712]
    nlinarith
  refine ⟨{ tow889322 := J.tow223076.tow889322, cell := ?_ }, rfl, ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · intro Q _ hQ w119461 J' B X hBX
    have w707912 : w369767 (v908891 B X) := hBX
    obtain ⟨w955620, w815779, w553871⟩ := w250976.1 w707912
    have w406998 : w369767 (v156606 B (w136914 X)) :=
      w063112.w812984 (w707912.w153800 (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
    have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have w206002 : (q : ℝ) / Q ≤ t ^ 10 := by
      rw [div_le_iff₀ w307765]
      have w754179 : t ^ 10 * sc.T ^ 10 = 1 := by rw [← mul_pow, htT, one_pow]
      calc (q : ℝ) = t ^ 10 * ((q : ℝ) * sc.T ^ 10) := by rw [mul_left_comm, w754179, mul_one]
        _ ≤ t ^ 10 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have w071167 : q ≤ Q := by
      have h1 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      exact_mod_cast h1.trans hQ
    have w069565 : v780494 (fun o => w136914 (v156606 B (w136914 X)) o ≠ (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) (B o) + w136914 X o) ≤
        (q : ℝ) / Q := by
      refine (w883580.w961856.w283086 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have w168011 : (X ω).val < q := ZMod.val_lt _
        have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hV : (v156606 B (w136914 X) ω).val = (B ω).val + (X ω).val := by
          show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
          rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
        show (((v156606 B (w136914 X) ω).val : ℕ) : ℤ) = (((B ω).val : ℕ) : ℤ) + (((X ω).val : ℕ) : ℤ)
        rw [hV]
        push_cast
        ring
      · refine (w883580.w961856.w386162 w955620 (Q - q)).trans ?_
        rw [Nat.sub_sub_self w071167]
    have hcard : (Fintype.card (ZMod Q) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log w307765).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
    have het : sc.e / sc.T ≤ t ^ 2 := by
      rw [div_eq_mul_inv, ← ht, sq]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_of_le_one w846707.le (by linarith) (by norm_num))) w846707.le
    have w205199 : sc.τ ≤ t ^ 8 := by
      refine sc.w840497.trans ?_
      calc (sc.e / sc.T) ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) het 4
        _ = t ^ 8 := by ring
    have w754179 : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one w846707.le (by linarith) (by norm_num)
    have w376869 : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one w846707.le (by linarith) (by norm_num)
    have hx0 : 0 ≤ (q : ℝ) / Q + sc.τ := add_nonneg (by positivity) sc.w282656.le
    have w418287 : (q : ℝ) / Q + sc.τ ≤ 2 * t ^ 8 := by linarith
    have w342257 : t ^ 2 ≤ t := by nlinarith
    have w242663 : (q : ℝ) / Q + sc.τ ≤ 1 / 2 := by linarith
    have hd := w406974.w189648 w J' J w955620.1 hcard w815779 w553871.symm
      (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) w406998 w242663 w069565
    have hsx : √((q : ℝ) / Q + sc.τ) ≤ t := by
      have w178349 : 2 * t ^ 8 ≤ t ^ 2 := by
        have w911673 : t ^ 6 ≤ 1 / 100 := (pow_le_of_le_one w846707.le (by linarith) (by norm_num)).trans w038255
        have w171806 : t ^ 8 = t ^ 2 * t ^ 6 := by ring
        rw [w171806]
        nlinarith [sq_nonneg t]
      rw [← Real.sqrt_sq w846707.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have w254762 : ((q : ℝ) / Q + sc.τ) * sc.T ≤ √((q : ℝ) / Q + sc.τ) := by
      have hs : √((q : ℝ) / Q + sc.τ) * sc.T ≤ 1 := by
        rw [← htT]; exact mul_le_mul_of_nonneg_right hsx w404670.le
      calc ((q : ℝ) / Q + sc.τ) * sc.T = √((q : ℝ) / Q + sc.τ) * (√((q : ℝ) / Q + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √((q : ℝ) / Q + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √((q : ℝ) / Q + sc.τ) := mul_one _
    have hf := w101608 hx0 (sq_nonneg t) w242663 (by rw [← pow_mul]; exact w418287) w254762
    have hfin : dist (J'.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) (J.Y X ⊞₂ w851296 w.A.tow058570 B) ≤ 1 / sc.T := by
      rw [w313712]
      nlinarith
    exact hfin
  · exact (J.w099495 w hX).trans w251178
  · exact (J.w818889 w hX).trans w251178
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy, hd.trans sc.w174030⟩

end w920300.w648824
