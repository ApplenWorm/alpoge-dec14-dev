module

public import P.M45919
public import P.M06834
public import P.M54847
public import P.M13535
public import P.M82569
public import P.M15783
public import P.M07097

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

theorem w092032 {k ν : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.range ν, w894435 (12 * k * 2 ^ s) ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have w101032 : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have w220495 : ∀ s ∈ Finset.range ν, w894435 (12 * k * 2 ^ s) ≤
      12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) := by
    intro s hs
    have hs' : s < ν := Finset.mem_range.1 hs
    have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := pow_le_pow_right₀ (by norm_num) hs'.le
    unfold w894435
    push_cast
    have hle : Real.log (2 * (12 * k * 2 ^ s)) ≤ 5 * Real.log (2 * k * (2 : ℝ) ^ ν) := by
      have e : (2 : ℝ) * (12 * k * 2 ^ s) = 12 * (2 * k * 2 ^ s) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (2 * k * 2 ^ s) ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ 12 * k * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left hle h0
  calc ∑ s ∈ Finset.range ν, w894435 (12 * k * 2 ^ s)
      ≤ ∑ s ∈ Finset.range ν, 12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) :=
        Finset.sum_le_sum w220495
    _ = 60 * k * (∑ s ∈ Finset.range ν, (2 : ℝ) ^ s) * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        have w969259 : ∑ s ∈ Finset.range ν, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := by
          have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) ν
          rw [this]; norm_num
        have w823810 : 0 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) := le_trans (Real.log_nonneg (by norm_num)) hL
        have : (0 : ℝ) ≤ 60 * k := by positivity
        gcongr

theorem w343152 {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) : w894435 (6 * k) ≤ 24 * k * R * Real.log (2 * k * R) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have w137266 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold w894435
  push_cast
  have e : (2 : ℝ) * (6 * k) = 6 * (2 * k) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 * k) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (2 * k * R) := le_trans (Real.log_nonneg (by norm_num)) hL
  have h3 : Real.log 6 + Real.log (2 * k) ≤ 4 * Real.log (2 * k * R) := by linarith
  have h4 : 6 * (k : ℝ) * (Real.log 6 + Real.log (2 * k)) ≤ 6 * k * (4 * Real.log (2 * k * R)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 24 * (k : ℝ) * Real.log (2 * k * R) ≤ 24 * k * R * Real.log (2 * k * R) := by
    have : (0 : ℝ) ≤ 24 * k * Real.log (2 * k * R) := by positivity
    nlinarith
  linarith

theorem w582277 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (E : w494126 A k) (node : Fin k → ℤ) (H R ν : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.w858857 v = w320320 (node v)) →
    (∀ v, E.R v = R) → R = 2 ^ ν →
      d.D (E.v892529 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, w225675 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨w171972, w221389, hD⟩ := w663427
  obtain ⟨w790561, w726338, hB⟩ := w921468
  obtain ⟨w534748, hF⟩ := w816126
  refine ⟨61 * w171972 + 25 * w790561 + |w534748|, fun A d k E node H R ν hk hinj hH hn w101753 w666257 w910168 => ?_⟩
  subst w910168
  have hz : ∀ v, w327685 (E.z v) (2 ^ ν) := fun v => by
    have h := E.int v
    rwa [w666257 v] at h
  have hfin : ∀ v, A.w152852 (E.z v) := E.fin
  have w837062 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w424931 : ∀ t, w760293 node d (2 ^ t) (w239560 E.z (2 ^ t)) ≤ w760293 node d 1 (w239560 E.z 1) +
      ∑ s ∈ Finset.range t, (w171972 * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (w322504.w553964 ((E.z v).step (i : ℝ)) + 1 - w322504.w553964 ((E.z v).step (1 - (i : ℝ)))) +
        w171972 * w894435 (12 * k * 2 ^ s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hD A d k node H (2 ^ t) E.z hinj hH hn Nat.one_le_two_pow hfin
      have e : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [e]
      linarith [h, ih]
  have hdy : ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
      (w322504.w553964 ((E.z v).step (i : ℝ)) + 1 - w322504.w553964 ((E.z v).step (1 - (i : ℝ)))) ≤
      ∑ v, w225675 (E.z v) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := w976254 (hz v) ν
    have e : ∀ t : ℕ, (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := fun t => pow_succ' 2 t
    simp only [e] at h
    simp_rw [← Finset.mul_sum]
    push_cast
    exact h
  have hsplit : ∑ s ∈ Finset.range ν, (w171972 * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (w322504.w553964 ((E.z v).step (i : ℝ)) + 1 - w322504.w553964 ((E.z v).step (1 - (i : ℝ)))) +
        w171972 * w894435 (12 * k * 2 ^ s)) =
      w171972 * k * Real.log (2 * H) * ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (w322504.w553964 ((E.z v).step (i : ℝ)) + 1 - w322504.w553964 ((E.z v).step (1 - (i : ℝ)))) +
        w171972 * ∑ s ∈ Finset.range ν, w894435 (12 * k * 2 ^ s) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  have w639332 : (0 : ℝ) ≤ w171972 * k * Real.log (2 * H) := by positivity
  have hA := mul_le_mul_of_nonneg_left hdy w639332
  have hM := mul_le_mul_of_nonneg_left (w092032 (ν := ν) hk) w221389
  have hbase := hB A d k node H (2 ^ ν) E.z hinj hH hn hfin hz
  have w288058 := mul_le_mul_of_nonneg_left (w343152 hk (Nat.one_le_two_pow (n := ν))) w726338
  have w431676 := hF A d k E node (2 ^ ν) hk hinj w101753 w666257 Nat.one_le_two_pow
  have w795580 := w032431 d E w666257
  have w593669 : w760293 node d (2 ^ ν) (w239560 E.z (2 ^ ν)) =
      d.deg (w239560 E.z (2 ^ ν)) - d.deg (pull node (2 ^ ν) (w239560 E.z (2 ^ ν))) := rfl
  have hst := w424931 ν
  rw [hsplit] at hst
  have hS : (0 : ℝ) ≤ ∑ v, w225675 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hE : (0 : ℝ) ≤ k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (0 : ℝ) ≤ Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity
  have w234689 : w534748 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) ≤
      |w534748| * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) := by
    rw [show w534748 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) =
      w534748 * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self w534748) hE
  have hT : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, w225675 (E.z v) ^ 2 := by positivity
  push_cast at w431676 hA hM hbase w288058 hst w234689 hE ⊢
  nlinarith [w431676, hA, hM, hbase, w288058, hst, w234689, hE, hT, w795580, w593669, abs_nonneg w534748]

theorem w613337 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (E : w494126 A k) (node : Fin k → ℤ) (H R : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.w858857 v = w320320 (node v)) →
    (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.v892529 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, w225675 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C, hC⟩ := w582277
  refine ⟨4 * |C|, fun A d k E node H R hk hinj hH hn w101753 w666257 hR => ?_⟩
  have hR1 : R ≤ 2 ^ (Nat.log 2 R + 1) := (Nat.lt_pow_succ_log_self (by norm_num) R).le
  have w043364 : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by omega : R ≠ 0)
    rw [pow_succ']
    omega
  have hint : ∀ v, w327685 (E.z v) (2 ^ (Nat.log 2 R + 1)) := fun v => by
    have h := E.int v
    rw [w666257 v] at h
    exact h.mono hR1
  let E' : w494126 A k := ⟨w904492.w942256.w669143 E.tov999155 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint, E.w858857, E.cast,
    E.one, E.fin, E.H, E.bound⟩
  have h := hC A d k E' node H (2 ^ (Nat.log 2 R + 1)) (Nat.log 2 R + 1) hk hinj hH hn w101753 (fun _ => rfl) rfl
  have hoff : E.w932892 (1, 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [w904492.v999155.v957874, E.cast v, w101753 v, w320320, w837720]
  have w423081 : E.v892529 (1, 0) = E'.v892529 (1, 0) := by
    rw [← E.tov999155.w775319 hoff, ← w904492.w942256.w618172 E.tov999155 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint (1, 0)]
    exact E'.tov999155.w775319 hoff
  have h' : d.D (E.v892529 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, w225675 (E.z v) ^ 2 +
      C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by
    rw [w423081]
    exact h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w599816 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp1 : (R : ℝ) ≤ ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) := by exact_mod_cast hR1
  have hp2 : ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast w043364
  have w837062 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hS : (0 : ℝ) ≤ ∑ v, w225675 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have w262360 : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have w463900 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (2 * k * R) := by
    have e1 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ Real.log (2 * (2 * k * R)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (x := 2) (y := 2 * (k : ℝ) * R) (by norm_num) (by positivity)] at e1
    linarith
  have w800614 : 0 ≤ Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have a1 : C * k * Real.log (2 * H) * ∑ v, w225675 (E.z v) ^ 2 ≤
      4 * |C| * k * Real.log (2 * H) * ∑ v, w225675 (E.z v) ^ 2 := by
    have hX : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, w225675 (E.z v) ^ 2 := by positivity
    have hc : C ≤ 4 * |C| := by linarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_right hc hX
    linarith
  have a2 : C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
      4 * |C| * k * R * Real.log (2 * k * R) := by
    have w597482 : (0 : ℝ) ≤ k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) *
        Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by positivity
    have hY : k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
        k * (2 * R) * (2 * Real.log (2 * k * R)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) w463900 w800614 (by positivity)
    have w747348 := mul_le_mul_of_nonneg_right (le_abs_self C) w597482
    have w583709 := mul_le_mul_of_nonneg_left hY (abs_nonneg C)
    nlinarith [w747348, w583709]
  linarith [h', a1, a2]

end w978382

end w920300.w403676
