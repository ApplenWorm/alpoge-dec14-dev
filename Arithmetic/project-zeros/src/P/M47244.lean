module
public import P.M51930
public import P.M21259
public import P.M11413
public import P.M52716
public import P.M40719
public import P.M27898
public import P.M75000
public import P.M74301
public import P.M67196
public import P.M81746
public import P.M44585

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w739743 (k H : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.w555175 k) (R : ℕ), E.H ≤ H → E.w932892 (0, 1) → 1 ≤ R → (∀ v, w904492.w327685 (E.z v) R) →
    h.v319926 (E.v892529 (0, 1)) ≤ ∑ v, h.v319926 (E.z v) + C * ∑ v, w225675 (E.z v) ^ 2 + C * R * Real.log (2 * R)

def w872713 (k H w357067 : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.w555175 k) (s : 𝓞 L) (R : ℕ), E.H ≤ H → NumberField.house ((s : 𝓞 L) : L) ≤ w357067 →
    E.w932892 (((s : 𝓞 L) : L), 1) → 1 ≤ R → (∀ v, w904492.w327685 (E.z v) R) →
      h.v319926 (E.v892529 (((s : 𝓞 L) : L), 1)) ≤
        ∑ v, h.v319926 (E.z v) + C * ∑ v, w225675 (E.z v) ^ 2 + C * R * Real.log (2 * R)

theorem v481252 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ w739743 h k H C := by
  obtain ⟨w873598, w039145, htop⟩ := w894836 h k H
  obtain ⟨w779472, hCs, hsum⟩ := w446707 h k H
  obtain ⟨Cb, w155199, hbase⟩ := w754964 h k H
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * w779472 + 4 * w873598 + 6 * w779472 + Cb / Real.log 2, by positivity, fun E R hH h₀ hR hz => ?_⟩
  have hfin : ∀ v, h.w152852 (E.z v) := E.fin
  set ν := Nat.clog 2 R with hν
  have w266118 : R ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) R
  have w062886 : 2 ^ ν ≤ 2 * R := by
    by_cases hR1 : R = 1
    · subst hR1
      simp [hν]
    · have h1 : 2 ^ ν.pred < R := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : ν ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at w266118
        omega
      have e : ν = ν.pred + 1 := (Nat.succ_pred_eq_of_ne_zero hpos).symm
      rw [e, pow_succ]
      omega
  have w484762 : ∀ v, w904492.w327685 (E.z v) (2 ^ ν) := fun v => (hz v).mono w266118
  have hzI : ∀ v, ∃ R' : ℕ, w904492.w327685 (E.z v) R' := fun v => ⟨R, hz v⟩
  set T : ℕ → Fin k → ℝ := fun i v => ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
    (w322504.w553964 ((E.z v).step (a : ℝ)) + 1 - w322504.w553964 ((E.z v).step (1 - (a : ℝ)))) with hT
  set f : ℕ → ℝ := fun i => v231836 h E (w278077 h E.z (2 ^ i)) (2 ^ i) with hf
  have w424931 : ∀ i, f i - w779472 * (2 : ℝ) ^ i * ∑ v, T i v - w779472 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      f (i + 1) := by
    intro i
    have key := hsum E hH h₀ E.z hfin hzI (2 ^ i) Nat.one_le_two_pow
    rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at key
    have e : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
    rw [e] at key
    exact key
  have hchain : ∀ n, f 0 - ∑ i ∈ Finset.range n,
      (w779472 * (2 : ℝ) ^ i * ∑ v, T i v + w779472 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [w424931 n]
  have w083895 : -Cb ≤ f 0 := by
    have := hbase E hH h₀ E.z hfin
    simpa [hf] using this
  have w409173 : v515891 h (w278077 h E.z (2 ^ ν)) (2 ^ ν) = v515891 h E.z (2 ^ ν) := by
    unfold v515891 w278077
    congr 1
    funext p
    rw [w560912.w664324]
    have hp : (p.2 : ℕ) < 2 * 2 ^ ν := p.2.isLt
    have hp' : ((p.2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ν := by exact_mod_cast hp
    have c1 : ¬ (((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ -(((2 ^ ν : ℕ) : ℝ≥0) : ℝ)) := by
      push_cast
      linarith
    have c2 : ((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ (((2 ^ ν : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ _)]
    rw [if_neg c1, if_pos c2]
  have hfν : f ν = h.w445346 (w528054 h E E.z (2 ^ ν)) - h.w445346 (v515891 h E.z (2 ^ ν)) := by
    simp only [hf, v231836, w528054, w868153]
    rw [w409173]
  have w578022 := htop E hH h₀ (2 ^ ν) Nat.one_le_two_pow w484762
  have hvb := w677417 h E.z hfin (2 ^ ν) w484762
  set N : ℝ := ∑ v, w225675 (E.z v) ^ 2 with hN
  have w595136 : 0 ≤ N := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v ≤ 4 * N := by
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v
        = ∑ i ∈ Finset.range ν, ∑ v, (2 : ℝ) ^ i * T i v :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v, ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * T i v := Finset.sum_comm
      _ ≤ ∑ v, 4 * w225675 (E.z v) ^ 2 :=
          Finset.sum_le_sum fun v _ => w976254 h (E.z v) (hfin v) ν
      _ = 4 * N := by rw [hN, Finset.mul_sum]
  have w599816 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w847583 : ((2 : ℝ) ^ ν) ≤ 2 * R := by exact_mod_cast w062886
  have w313588 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have w692777 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have w966046 : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (by linarith) (by linarith)
  have w969259 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have w455866 : Real.log (4 * (2 : ℝ) ^ ν) ≤ 3 * Real.log (2 * R) := by
    calc Real.log (4 * (2 : ℝ) ^ ν) ≤ Real.log (4 * (2 * R)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log (2 * R) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log (2 * R) := by linarith
  have w762544 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      6 * ((R : ℝ) * Real.log (2 * R)) := by
    have w308160 : 0 ≤ Real.log (4 * (2 : ℝ) ^ ν) := Real.log_nonneg (by nlinarith)
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.log_le_log (by positivity) ?_
          have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
          linarith
      _ = (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i) * Real.log (4 * (2 : ℝ) ^ ν) := by rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ ν * Real.log (4 * (2 : ℝ) ^ ν) := mul_le_mul_of_nonneg_right w969259 w308160
      _ ≤ (2 * R) * (3 * Real.log (2 * R)) := mul_le_mul w847583 w455866 w308160 (by linarith)
      _ = 6 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hcast : (((2 ^ ν : ℕ) : ℝ)) = (2 : ℝ) ^ ν := by push_cast; ring
  have w343997 : w873598 * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * ((2 ^ ν : ℕ) : ℝ)) ≤ 4 * w873598 * ((R : ℝ) * Real.log (2 * R)) := by
    rw [hcast]
    have hl : Real.log (2 * (2 : ℝ) ^ ν) ≤ 2 * Real.log (2 * R) := by
      calc Real.log (2 * (2 : ℝ) ^ ν) ≤ Real.log (2 * (2 * R)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (2 * R) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * R) := by linarith
    have w308160 : 0 ≤ Real.log (2 * (2 : ℝ) ^ ν) := Real.log_nonneg (by linarith)
    calc w873598 * (2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν) = w873598 * ((2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν)) := by ring
      _ ≤ w873598 * ((2 * R) * (2 * Real.log (2 * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w847583 hl w308160 (by linarith)) w039145
      _ = 4 * w873598 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have w367314 : Cb ≤ Cb / Real.log 2 * ((R : ℝ) * Real.log (2 * R)) := by
    have h1 : Real.log 2 ≤ (R : ℝ) * Real.log (2 * R) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ w667311]
    exact mul_le_mul_of_nonneg_left h1 w155199
  have hc := hchain ν
  have hsplit : ∑ i ∈ Finset.range ν,
      (w779472 * (2 : ℝ) ^ i * ∑ v, T i v + w779472 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) =
      w779472 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v +
        w779472 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hc
  have t1 := mul_le_mul_of_nonneg_left hnorm hCs
  have t2 := mul_le_mul_of_nonneg_left w762544 hCs
  have w823203 : 0 ≤ (4 * w873598 + 6 * w779472 + Cb / Real.log 2) * N := by positivity
  have w748634 : 0 ≤ 4 * w779472 * ((R : ℝ) * Real.log (2 * R)) := by positivity
  rw [hfν] at hc
  rw [hvb] at hc
  nlinarith [w578022, w343997, w367314, w083895, hc, t1, t2, w823203, w748634]

theorem w178086 (k H w357067 : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ w872713 h k H w357067 C := by
  obtain ⟨C, hC, w495259⟩ := v481252 h k (2 * H * (1 + w357067))
  refine ⟨C, hC, fun E s R hH hs hoff hR hz => ?_⟩
  set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with w228540
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
  set hs' := NumberField.house (s : L)
  have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
  have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have w609581 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
  have w091241 : (E.H : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : hs' ≤ w357067 := hs
  have w400209 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w023342 : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ ((2 * H * (1 + w357067) : ℕ) : ℝ) := by
    intro v i j
    have e : (((E.w858857 v * γ) i j : 𝓞 L) : L) = ((E.w858857 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
        ((E.w858857 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    rw [e]
    refine (NumberField.house_add_le _ _).trans ?_
    refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
    have h1 := E.bound v i 0
    have h2 := E.bound v i 1
    have g1 := w609581 0 j
    have g2 := w609581 1 j
    have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
    have w570428 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
    have m1 := NumberField.house_nonneg ((E.w858857 v i 0 : 𝓞 L) : L)
    have w066881 := NumberField.house_nonneg ((E.w858857 v i 1 : 𝓞 L) : L)
    push_cast
    have w152520 : (0 : ℝ) ≤ H := by linarith
    nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 w570428 (by linarith),
      mul_le_mul w091241 (by linarith : 1 + hs' ≤ 1 + (w357067 : ℝ)) (by linarith) w152520]
  have w119855 : 1 ≤ 2 * H * (1 + w357067) := by
    have := E.one_le
    have : 1 ≤ H := le_trans this hH
    nlinarith
  have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
  have w325487 : E.w932892 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
  have key := w495259 (w888500.move h E γ hγ _ w119855 w023342) R (w888500.w289700 E γ hγ _ w119855 w023342).le
    (w888500.w299417 E γ hγ _ w119855 w023342 w325487) hR hz
  rw [w888500.w390476 E γ hγ _ w119855 w023342 w325487, hcol, w888500.w313506] at key
  exact key

end w920300.v493898.w704916
