import Mathlib
import P.M28223
import P.M62824
import P.M45796
import P.M81519
import P.M44476
import P.M11158
import P.M86995
import P.M33585
import P.M68368
import P.M85954

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.F.w233516

open w733392 w733392.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem w931234 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem w638318 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem w240154 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem w467682 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (w638318 fr) (w931234 fr)

theorem w105065 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := w931234 fr
  have h2 := w240154 fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem w728843 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem w282831 (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have w575353 := w728843 fr 0
  have r1 := w728843 fr 1
  have r2 := w728843 fr 2
  have w754179 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have w739633 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have w627721 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ w754179 (by linear_combination r1 - w575353)
  have w165832 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ w739633 (by linear_combination r2 - w575353)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination w165832 - w627721)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have w490815 : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at w627721; linear_combination w627721
  refine ⟨v2, w490815, ?_⟩
  rw [v2, w490815] at w575353
  linear_combination w575353

theorem v638593 [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, w490815, v6⟩ := w282831 fr
  have w754179 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have w739633 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have w905567 : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination w490815 / 2
  have w094963 : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have w905775 : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, w905567]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, w905567, v6] at w094963
      rw [v2, w905567, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * w094963
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, w905775, hΔ]
  unfold Frame.lam
  have w594988 : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one w754179]
  field_simp
  ring

end Frames

theorem w602338 (a D k M ν w079641 w568345 R w575353 ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (w200276 : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (w768391 : k * ν ≤ 1) (w667311 : 0 ≤ w079641) (w753292 : w079641 ≤ w568345)
    (w599581 : 1 ≤ w568345) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : w575353 ≤ D * R)
    (w203289 : R ≤ w079641 + 24 * ν * (2 * (h + 1) + 20 * w079641))
    (w392273 : ρ ≤ D * (2 * M + w568345 + D * R + D ^ 3 * ((10 * (h + 1) + 50 * w568345) / k + M)))
    (hU : h ≤ a * (1 + w575353 + ρ)) :
    102 * (h + 1) ≤ k * M * w568345 := by
  have w532320 : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * w568345) / k with w512847
  have w019127 : 0 ≤ Z := by positivity
  have w759933 : k * Z = 10 * (h + 1) + 50 * w568345 := by rw [w512847]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have w109557 : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + w575353 + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + w568345 + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have w823203 : D * (2 * M + w568345) ≤ D ^ 4 * (2 * M + w568345) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have w748634 : D * (2 * M + w568345 + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + w568345) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [w748634] at w392273
    nlinarith
  have w736210 : 0 ≤ 1 + 2 * R + 3 * M + w568345 + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + w568345 + Z) := by
    calc h ≤ a * (1 + w575353 + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + w568345 + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + w568345 + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + w568345 + Z) := mul_le_mul_of_nonneg_right w200276 w736210
  have w942730 : k * R ≤ k * w568345 + 24 * (2 * (h + 1) + 20 * w568345) := by
    have s1 : k * R ≤ k * (w079641 + 24 * ν * (2 * (h + 1) + 20 * w079641)) := mul_le_mul_of_nonneg_left w203289 w532320.le
    have s2 : k * (w079641 + 24 * ν * (2 * (h + 1) + 20 * w079641)) = k * w079641 + (k * ν) * (24 * (2 * (h + 1) + 20 * w079641)) := by ring
    have w624511 : (k * ν) * (24 * (2 * (h + 1) + 20 * w079641)) ≤ 1 * (24 * (2 * (h + 1) + 20 * w079641)) :=
      mul_le_mul_of_nonneg_right w768391 (by positivity)
    have w886459 : k * w079641 ≤ k * w568345 := mul_le_mul_of_nonneg_left w753292 w532320.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * w568345) + 106 * (h + 1) + 1010 * w568345 := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * w568345 + k * Z := by linarith
    rw [w759933] at this
    linarith
  have hML : 1 ≤ M * w568345 := by nlinarith
  have m1 : M ≤ M * w568345 := le_mul_of_one_le_right (by linarith) w599581
  have w066881 : w568345 ≤ M * w568345 := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * w568345) ≤ k * (7 * (M * w568345)) := mul_le_mul_of_nonneg_left (by linarith) w532320.le
  have h4 : 1024 * (M * w568345) ≤ k * (M * w568345) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem w562982 (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.w229605 k) ^ 9 ≤ k ^ w456038 := by
  unfold Core.w229605 w456038
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w945708 (k : ℕ) (hk : 1024 ≤ k) (hj h w568345 : ℝ) (w599581 : 1 ≤ w568345)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.w229605 k : ℝ) * w568345) :
    hj ≤ (k : ℝ) ^ w456038 * w568345 := by
  have w463900 : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have w089285 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [w089285]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.w229605 k : ℝ) := by
    have : 1 ≤ Core.w229605 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.w229605 k : ℝ) with w357003
  have p0 : 1 ≤ k * M * w568345 := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * w568345) := by linarith
  have p2 : 15 * (k * M * w568345) ≤ k * (k * M * w568345) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w042049 : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ w456038 := by
    have : k * (k * Core.w229605 k) ≤ k ^ w456038 := by
      unfold Core.w229605 w456038
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [w357003]
    exact_mod_cast this
  calc hj ≤ k * (k * M * w568345) := p1.trans p2
    _ = (k * (k * M)) * w568345 := by ring
    _ ≤ (k : ℝ) ^ w456038 * w568345 := mul_le_mul_of_nonneg_right w042049 (by linarith)

theorem w526509 {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end w733392.F.w233516

namespace w733392.F

open w733392 w733392.F w733392.G NumberField IsDedekindDomain

theorem w037041 : w155643 := by
  intro w504469 w671926 A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ w176945 A B (Module.finrank ℚ K) ^ w456038
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := w936218 hA B hd
    have w128625 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have w978939 : w192698 W N T := ⟨w128625, hT, hσ⟩
    obtain ⟨fr⟩ := w665829 K W
    have h1 := w671926 A B hA hU K W N T w978939 hN fr
    have hj := w233516.v638593 fr
    have h2 := w987207 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := w504469 (AlgebraicClosure K) fr.lam (w233516.w467682 fr) (w233516.w105065 fr)
    rw [← hj, h2] at h3
    exact w233516.w945708 _ hk _ _ _ (w233516.w526509 w128625) h3 h1

theorem w614227 : w315636 := by
  intro w591794 w841551 w489504 w203289 w392273 A B hA hU K _ _ W _ N T w978939 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := w936218 hA B hd
  have w128625 : 0 < N := w978939.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w128625
  generalize w082246 : w176945 A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have w599581 := w233516.w526509 w128625
  have hM : (1 : ℝ) ≤ (Core.w229605 k : ℝ) := by
    have : 1 ≤ Core.w229605 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = v818239 fr.lam + 1 := rfl
  have hh := w435240.w663510 fr.lam
  have hK0 : fr.w467429 ≠ 0 := fun h => w233516.w467682 fr (congrArg Subtype.val h)
  have hK1 : fr.w467429 ≠ 1 := fun h => w233516.w105065 fr (congrArg Subtype.val h)
  let w702372 : w064696 fr.w467429 := ⟨fr.w467429, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have w783849 : w702372 ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have w254759 : w702372 ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have w723382 := hU (w064696 fr.w467429) w702372 w783849 w254759
  have w767044 : v818239 w702372 = v818239 fr.lam := by
    have a := w987207 (w064696 fr.w467429) (w646443 W) (algebraMap (w064696 fr.w467429) (w646443 W)) w702372
    have b := w987207 (w646443 W) (AlgebraicClosure K) (algebraMap (w646443 W) (AlgebraicClosure K)) fr.w467429
    have a' : v818239 fr.w467429 = v818239 w702372 := a
    have b' : v818239 fr.lam = v818239 fr.w467429 := b
    exact (b'.trans a').symm
  rw [w767044] at w723382
  have w143865 : 1 ≤ Module.finrank ℚ (w064696 fr.w467429) := Module.finrank_pos
  have w614734 : Module.finrank ℚ (w064696 fr.w467429) ≤ Module.finrank ℚ (w646443 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (w064696 fr.w467429).val.toLinearMap) Subtype.val_injective
  have hd' := w591794 K W
  have hfr := w841551 (w064696 fr.w467429) (w646443 W) (algebraMap (w064696 fr.w467429) (w646443 W)) w702372 w783849 w254759
  have hr0 := (w489504 (w064696 fr.w467429) w702372 w783849 w254759).1
  have hR := (w489504 (w646443 W) fr.w467429 hK0 hK1).1
  have w287449 := w203289 K W N T w978939 fr
  have w858346 := w392273 K W N T w978939 fr k hk
  rw [hH] at w287449 w858346 ⊢
  have w511102 : (Module.finrank ℚ (w064696 fr.w467429) : ℝ) * w475315 (w064696 fr.w467429) w702372 ≤
      (Module.finrank ℚ (w646443 W) : ℝ) * w475315 (w646443 W) fr.w467429 := hfr
  generalize Module.finrank ℚ (w064696 fr.w467429) = n0 at *
  generalize Module.finrank ℚ (w646443 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have w160907 : (1 : ℝ) ≤ n0 := by exact_mod_cast w143865
  have w059541 : (n0 : ℝ) ≤ d' := by exact_mod_cast w614734
  have w836134 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases w858346 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.w229605 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.w229605 k : ℝ) ≤ (Core.w229605 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) w599581
    nlinarith
  · exfalso
    have h1 := w233516.w562982 k hk
    have h2 : (16 * Core.w229605 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.w229605 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have w200276 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) w059541 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) w836134 _
      have w915672 : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← w082246]; exact Nat.le_ceil _
      have w905775 : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have w383179 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 w905775) (by linarith)
      have w550517 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have w768391 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have w533919 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold w456038; norm_num)) hN)
        exact_mod_cast this
      have w844260 : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) w533919 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 w844260
    have w667311 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have w753292 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have w342705 : w475315 (w064696 fr.w467429) w702372 ≤ (d' : ℝ) * w475315 (w646443 W) fr.w467429 := by nlinarith
    have key := w233516.w602338 (A * (n0 : ℝ) ^ B) d' k (Core.w229605 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (w475315 (w646443 W) fr.w467429) (w475315 (w064696 fr.w467429) w702372)
      (w280798 (w064696 fr.w467429)) (v818239 fr.lam) (by positivity) (by linarith) w200276 hk' hM (by positivity) w768391 w667311 w753292
      w599581 hh hR w342705 w287449 h w723382
    have : 0 ≤ v818239 fr.lam + 1 := by linarith
    linarith

theorem w125170 : w200760 → G.w577028 → G.w490844 → G.w442744 → w931733 :=
  fun hd hf hr hj _ w203289 w392273 => w037041 hj (w614227 hd hf hr w203289 w392273)

end w733392.F
