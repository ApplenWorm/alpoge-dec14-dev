module

public import P.M45919
public import P.M01312
public import P.M01872
public import P.M52287

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

private def w317636 (a x : ℝ) : ℝ := (max 0 (min x |a|)) ^ 2

private theorem w685496 (a : ℝ) {x y : ℝ} (h : x ≤ y) : w317636 a x ≤ w317636 a y := by
  unfold w317636
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_min h le_rfl)) 2

private theorem w750125 (a x : ℝ) : w317636 a x ≤ a ^ 2 := by
  unfold w317636
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg a) (min_le_right _ _)) 2

private theorem w461081 (a : ℝ) : w317636 a 0 = 0 := by
  unfold w317636
  rw [min_eq_left (abs_nonneg a)]
  simp

private theorem w405602 (a : ℝ) (t i : ℕ) (hi : 2 ^ t < i) :
    (2 : ℝ) ^ t * ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤
      w317636 a ((i : ℝ) - 1) - w317636 a ((i : ℝ) - 2) := by
  have h1t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2t : (2 : ℝ) ^ t + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
  have hmono := w685496 a (show (i : ℝ) - 2 ≤ (i : ℝ) - 1 by linarith)
  have w641148 : (i : ℝ) - 1 ≤ |a| → (2 : ℝ) ^ t ≤ w317636 a ((i : ℝ) - 1) - w317636 a ((i : ℝ) - 2) := by
    intro ha
    unfold w317636
    rw [min_eq_left ha, min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs with ha hb hb
  · linarith
  · have := w641148 (by rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · have := w641148 (by rw [abs_of_neg (by linarith)]; linarith)
    linarith
  · linarith

private theorem w545515 (f : ℝ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, (f ((i : ℝ) - 1) - f ((i : ℝ) - 2)) = f ((n : ℝ) - 1) - f ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih]
    push_cast
    ring_nf

private theorem w246620 (a : ℝ) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤ a ^ 2 := by
  calc _ ≤ ∑ t ∈ Finset.range ν, ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          (w317636 a ((i : ℝ) - 1) - w317636 a ((i : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => w405602 a t i (Finset.mem_Ioc.1 hi).1
    _ = ∑ t ∈ Finset.range ν, (w317636 a ((2 : ℝ) ^ (t + 1) - 1) - w317636 a ((2 : ℝ) ^ t - 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [w545515 _ _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))]
        push_cast
        rfl
    _ = w317636 a ((2 : ℝ) ^ ν - 1) - w317636 a ((2 : ℝ) ^ 0 - 1) :=
        Finset.sum_range_sub (fun t => w317636 a ((2 : ℝ) ^ t - 1)) ν
    _ ≤ a ^ 2 := by
        rw [pow_zero, sub_self, w461081, sub_zero]
        exact w750125 a _

private theorem w827494 (F : ℝ → ℝ) (b : ℕ) :
    ∑ m : Fin (2 * (2 * b)), (if (m : ℕ) < b then F (2 * (b : ℝ) - m) else
      if (m : ℕ) < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) := by
  have hfin := Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) (2 * (2 * b))
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive _ (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have h1 : ∑ m ∈ Finset.range b, (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = ∑ m ∈ Finset.range b, F (2 * (b : ℝ) - m) :=
    Finset.sum_congr rfl fun m hm => by simp only [Finset.mem_range.1 hm, ↓reduceIte]
  have h2 : ∑ m ∈ Finset.Ico b (3 * b), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, h', ↓reduceIte]
  have h3 : ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (1 - F (2 * (b : ℝ) - m)) :=
    Finset.sum_congr rfl fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, show ¬ m < 3 * b by omega, ↓reduceIte]
  rw [h1, h2, h3, zero_add]
  have hsplit : ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) =
      ∑ i ∈ Finset.Ioc b (2 * b), F i + ∑ i ∈ Finset.Ioc b (2 * b), (1 - F (1 - i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun m => 2 * b - m) (fun i => 2 * b - i) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      rw [Nat.cast_sub (by omega : a ≤ 2 * b)]
      push_cast
      ring_nf
  · refine Finset.sum_nbij' (fun m => m + 1 - 2 * b) (fun i => i + 2 * b - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega : 2 * b ≤ a + 1)]
      push_cast
      ring_nf

theorem w663427 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : v746865) (d : v622112 A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (z : Fin k → A.M.F),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b → (∀ v, A.w152852 (z v)) →
      w760293 node d (2 * b) (w239560 z (2 * b)) ≤ w760293 node d b (w239560 z b) +
        C * k * b * Real.log (2 * H) * ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
          (w322504.w553964 ((z v).step (i : ℝ)) + 1 - w322504.w553964 ((z v).step (1 - (i : ℝ)))) +
        C * w894435 (12 * k * b) := by
  classical
  obtain ⟨C, hC⟩ := w651316
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro A d k node H b z hinj hH w925635 hb hz
  let w851666 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => (z v).step (2 * (b : ℝ) - m)
  let w383021 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤
  let w647341 : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => w851666 v m ⊓ w383021 v m
  have e2 : w239560 z (2 * b) = w477984 w851666 := by
    simp only [w239560, w477984, w851666, Nat.cast_mul, Nat.cast_ofNat]
  have e1 : w540493 z b = w477984 w383021 := rfl
  have w304552 : ∀ v, Monotone (w851666 v) := fun v m m' h => (z v).anti (by
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith)
  have hm1 : ∀ v, Monotone (w383021 v) := by
    intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    have hr : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h'
    simp only [w383021]
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact (z v).anti (by linarith) | omega
  have hm0 : ∀ v, Monotone (w647341 v) := fun v => (w304552 v).inf (hm1 v)
  have w503105 : ∀ v m, A.v968609 (w851666 v m) := fun v m => (hz v).2 _
  have hw1 : ∀ v m, A.v968609 (w383021 v m) := by
    intro v m
    simp only [w383021]
    split_ifs
    exacts [w870049, (hz v).2 _, w515103]
  have hw0 : ∀ v m, A.v968609 (w647341 v m) := fun v m => w067405 (w503105 v m) (hw1 v m)
  have hb2 : 1 ≤ 2 * b := by omega
  have l1 := hC A d k node H (2 * b) w851666 w647341 hinj hH w925635 hb2 w304552 hm0 (fun v m => inf_le_left) w503105 hw0
  have w079641 := hC A d k node H (2 * b) w383021 w647341 hinj hH w925635 hb2 hm1 hm0 (fun v m => inf_le_right) hw1 hw0
  obtain ⟨w693590, w920222⟩ := w590995 node d hinj hb hz
  have w681092 : w760293 node d (2 * b) (w477984 w383021) = w760293 node d b (w239560 z b) := by
    rw [← e1]
    unfold w760293
    rw [w693590, w920222]
  have hlg : ∀ U : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit,
      w322504.w553964 (w477984 U) = ∑ v, ∑ m, w322504.w553964 (U v m) := by
    intro U
    unfold w477984
    rw [w322504.w476142]
    simp only [w904492.w918782]
  have w989843 : ∀ v, ∑ m, w322504.w553964 (w851666 v m) - ∑ m, w322504.w553964 (w647341 v m) +
      (∑ m, w322504.w553964 (w383021 v m) - ∑ m, w322504.w553964 (w647341 v m)) = ∑ i ∈ Finset.Ioc b (2 * b),
        (w322504.w553964 ((z v).step (i : ℝ)) + 1 - w322504.w553964 ((z v).step (1 - (i : ℝ)))) := by
    intro v
    rw [← w827494 (fun x => w322504.w553964 ((z v).step x)) b, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [w647341, w383021, w851666]
    split_ifs
    · rw [inf_bot_eq, w322504.w629957]
      ring
    · rw [inf_idem]
      ring
    · rw [inf_top_eq, w113337.w038050 A Unit]
      simp
  have hS : w322504.w553964 (w477984 w851666) - w322504.w553964 (w477984 w647341) + (w322504.w553964 (w477984 w383021) - w322504.w553964 (w477984 w647341)) =
      ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
        (w322504.w553964 ((z v).step (i : ℝ)) + 1 - w322504.w553964 ((z v).step (1 - (i : ℝ)))) := by
    rw [hlg, hlg, hlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => w989843 v
  have hS0 : 0 ≤ ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (w322504.w553964 ((z v).step (i : ℝ)) + 1 - w322504.w553964 ((z v).step (1 - (i : ℝ)))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => ?_
    have h0 := w322504.w847496 ((z v).step (i : ℝ))
    have h1 : w322504.w553964 ((z v).step (1 - (i : ℝ))) ≤ 1 := by
      have := w322504.w168669 (le_top : (z v).step (1 - (i : ℝ)) ≤ ⊤)
      rw [w113337.w038050 A Unit] at this
      simpa using this
    linarith
  rw [e2, ← w681092]
  rw [show 6 * k * (2 * b) = 12 * k * b by ring] at l1 w079641
  push_cast at l1 w079641
  set S := ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (w322504.w553964 ((z v).step (i : ℝ)) + 1 - w322504.w553964 ((z v).step (1 - (i : ℝ)))) with w677583
  have w463900 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  have hL : 0 ≤ (k : ℝ) * b * Real.log (2 * (H : ℝ)) * S := by positivity
  have w575453 : 0 ≤ w894435 (12 * k * b) := w075866 _
  have w775492 := le_abs_self C
  have a1 := le_trans (le_abs_self _) l1
  have a2 := le_trans (neg_le_abs _) w079641
  have p1 : 0 ≤ (|C| - C) * ((k : ℝ) * b * Real.log (2 * (H : ℝ)) * S) := mul_nonneg (by linarith) hL
  have p2 : 0 ≤ (|C| - C) * w894435 (12 * k * b) := mul_nonneg (by linarith) w575453
  have key : (w322504.w553964 (w477984 w851666) - w322504.w553964 (w477984 w647341)) * (C * k * (2 * b) * Real.log (2 * H)) +
      (w322504.w553964 (w477984 w383021) - w322504.w553964 (w477984 w647341)) * (C * k * (2 * b) * Real.log (2 * H)) =
      2 * C * k * b * Real.log (2 * H) * S := by
    rw [← hS]
    ring
  nlinarith

theorem w976254 {A : v746865} {z : A.M.F} {R : ℕ} (hz : w327685 z R) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      (w322504.w553964 (z.step (i : ℝ)) + 1 - w322504.w553964 (z.step (1 - (i : ℝ)))) ≤ w225675 z ^ 2 := by
  classical
  have w107972 : ∀ S : A.M.Sub Unit, w357961.val S = w322504.w553964 S := fun S => w322504.w230914 S
  have w749115 : w357961.v296260 (A.M.Sub Unit) = 1 := by
    rw [w357961.v296260, w107972, w113337.w038050 A Unit]
    simp
  have hT : ∀ i : ℕ, w322504.w553964 (z.step (i : ℝ)) + 1 - w322504.w553964 (z.step (1 - (i : ℝ))) =
      ∫ a, ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.v008408 := by
    intro i
    have hI1 : MeasureTheory.Integrable ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ)) z.v008408 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (1 - (i : ℝ))).indicator (1 : ℝ → ℝ)) z.v008408 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_indicator_one measurableSet_Ici,
      MeasureTheory.integral_indicator_one measurableSet_Iio, w560912.w212221, w560912.w600026, w749115, w107972, w107972]
    ring
  have hint : ∀ t i : ℕ, MeasureTheory.Integrable
      (fun a => (Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) z.v008408 :=
    fun t i => ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.v008408 := (w560912.w292617 z).integrable_sq
  rw [w560912.w748461]
  calc _ = ∫ a, ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.v008408 := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hint t i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => hT i)
    _ ≤ ∫ a, a ^ 2 ∂z.v008408 :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _) hsq fun a => w246620 a ν

end w978382

end w920300.w403676
