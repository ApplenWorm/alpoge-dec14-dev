module

public import P.M45919
public import P.M01872
public import P.M01312
public import P.M10210
public import P.M87874

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

namespace w445006

variable {A : v746865} {k : ℕ}

theorem w933068 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) :
    w322504.w553964 (w477984 U) = ∑ v, ∑ m, w322504.w553964 (U v m) := by
  unfold w477984
  rw [w322504.w476142]
  simp only [w904492.w918782]

theorem w379543 (f : Fin (2 * 1) → ℝ) : ∑ m, f m = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ :=
  Fin.sum_univ_two f

def w999170 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => if (m : ℕ) = 0 then ⊥ else (z v).step 0

def w604162 : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun _ m => if (m : ℕ) = 0 then ⊥ else ⊤

def w452895 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => (z v).step (((1 : ℕ) : ℝ) - m)

theorem w962644 (z : Fin k → A.M.F) : w239560 z 1 = w477984 (w452895 z) := rfl

theorem w654285 (z : Fin k → A.M.F) :
    w322504.w553964 (w477984 (w452895 z)) = ∑ v, (w322504.w553964 ((z v).step 1) + w322504.w553964 ((z v).step 0)) ∧
    w322504.w553964 (w477984 (w999170 z)) = ∑ v, w322504.w553964 ((z v).step 0) ∧
    w322504.w553964 (w477984 (w604162 (A := A) (k := k))) = ∑ _v : Fin k, (1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [w933068]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [w379543]
    simp [w452895]
  · rw [w933068]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [w379543]
    simp [w999170, w322504.w629957]
  · rw [w933068]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [w379543]
    simp [w604162, w322504.w629957, w322504.w038050, A.tow058570.mass]

theorem w309772 (y : A.M.F) (a : ℝ) : w322504.w553964 (y.step a) ≤ 1 := by
  calc w322504.w553964 (y.step a) ≤ w322504.w553964 (⊤ : A.M.Sub Unit) := w322504.w168669 le_top
    _ = 1 := by simp [w322504.w038050, A.tow058570.mass]

theorem v043199 (z : Fin k → A.M.F) (hz : ∀ v, A.w152852 (z v)) :
    (∀ v, Monotone (w452895 z v)) ∧ (∀ v, Monotone (w999170 z v)) ∧ (∀ v, Monotone (w604162 (A := A) (k := k) v)) ∧
    (∀ v m, w999170 z v m ≤ w452895 z v m) ∧ (∀ v m, w999170 z v m ≤ w604162 (A := A) (k := k) v m) ∧
    (∀ v m, A.v968609 (w452895 z v m)) ∧ (∀ v m, A.v968609 (w999170 z v m)) ∧ (∀ v m, A.v968609 (w604162 (A := A) (k := k) v m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m m' h
    show (z v).step _ ≤ (z v).step _
    apply (z v).anti
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [w999170]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [w604162]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m
    simp only [w999170, w452895]
    split_ifs with h1
    · exact bot_le
    · apply (z v).anti
      have : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      push_cast
      linarith
  · intro v m
    simp only [w999170, w604162]
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro v m
    exact (hz v).2 _
  · intro v m
    simp only [w999170]
    split_ifs
    · exact v746865.w870049
    · exact (hz v).2 _
  · intro v m
    simp only [w604162]
    split_ifs
    · exact v746865.w870049
    · exact v746865.w515103

end w445006

open w445006

theorem w921468 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : v746865) (d : v622112 A) (k : ℕ) (node : Fin k → ℤ) (H R : ℕ)
    (z : Fin k → A.M.F), Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, A.w152852 (z v)) →
    (∀ v, w327685 (z v) R) →
      w760293 node d 1 (w239560 z 1) ≤ C * k * Real.log (2 * H) * ∑ v, w225675 (z v) ^ 2 + C * w894435 (6 * k) := by
  obtain ⟨C0, w819175⟩ := w651316
  refine ⟨2 * max C0 0, by positivity, fun A d k node H R z hinj hH w925635 hz hR => ?_⟩
  have w837062 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have w463900 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w575453 : 0 ≤ w894435 (6 * k) := w075866 _
  have w975611 : 0 ≤ max C0 0 := le_max_right _ _
  have w630840 : C0 ≤ max C0 0 := le_max_left _ _
  obtain ⟨w351207, hmM, w172686, w399561, w400025, w945463, w777156, hwB⟩ := v043199 z hz
  have h1 := w819175 A d k node H 1 (w452895 z) (w999170 z) hinj hH w925635 le_rfl w351207 hmM w399561 w945463 w777156
  have h2 := w819175 A d k node H 1 (w604162 (A := A)) (w999170 z) hinj hH w925635 le_rfl w172686 hmM w400025 hwB w777156
  have h0 : w760293 node d 1 (w477984 (w604162 (A := A) (k := k))) = 0 := w317735 node d hinj
  obtain ⟨w697152, w234606, w635617⟩ := w654285 z
  rw [w697152, w234606] at h1
  rw [w635617, w234606] at h2
  have hA : ∑ v, (w322504.w553964 ((z v).step 1) + w322504.w553964 ((z v).step 0)) - ∑ v, w322504.w553964 ((z v).step 0) =
      ∑ v, w322504.w553964 ((z v).step 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ _v : Fin k, (1 : ℝ) - ∑ v, w322504.w553964 ((z v).step 0) = ∑ v, (1 - w322504.w553964 ((z v).step 0)) := by
    rw [← Finset.sum_sub_distrib]
  rw [hA] at h1
  rw [hB] at h2
  simp only [Nat.cast_one, mul_one] at h1 h2
  have w860464 := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [h0] at h2'
  have ha : 0 ≤ ∑ v, w322504.w553964 ((z v).step 1) := Finset.sum_nonneg fun v _ => w322504.w847496 _
  have hb : 0 ≤ ∑ v, (1 - w322504.w553964 ((z v).step 0)) :=
    Finset.sum_nonneg fun v _ => by linarith [w309772 (z v) 0]
  have hD : ∑ v, w322504.w553964 ((z v).step 1) + ∑ v, (1 - w322504.w553964 ((z v).step 0)) ≤ ∑ v, w225675 (z v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := w738830.w194272 (hR v)
    linarith
  have hN : 0 ≤ ∑ v, w225675 (z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hK : C0 * k * Real.log (2 * H) ≤ max C0 0 * k * Real.log (2 * H) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w630840 hk) w463900
  have hK0 : 0 ≤ max C0 0 * k * Real.log (2 * H) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_right hD hK0
  have w694113 := mul_le_mul_of_nonneg_right w630840 w575453
  have w033666 := mul_nonneg hN hK0
  rw [w962644]
  nlinarith [e1, e2, w694113, w033666, w860464, h2']

end w978382

end w920300.w403676
