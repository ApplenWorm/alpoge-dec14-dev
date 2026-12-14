import Mathlib
import P.M28223
import P.M66642
import P.M79135
import P.M36858
import P.M86995
import P.M29465
import P.M33585
import P.M82181
import P.M81695
import P.M39547
import P.M47083
import P.M39209
import P.M83404
import P.M68948

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.w905897.w414074

open w733392 w733392.F w733392.G NumberField IsDedekindDomain

def w452318 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], w491394 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : w300491 W),
      w192698 W N T → w176945 A B (Module.finrank ℚ K) ^ w456038 < N → ∀ fr : Frame W,
        fr.H ≤ (w176945 A B (Module.finrank ℚ K) : ℝ) * (Core.w229605 (w176945 A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem w104141 (w591794 : w200760) (w841551 : G.w577028) (w489504 : G.w490844) (w203289 : w096868) (w392273 : w141515) :
    w452318 := by
  intro A B hA K _ _ hU W _ N T w978939 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := w936218 hA B hd
  have w128625 : 0 < N := w978939.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w128625
  have hK0 : fr.w467429 ≠ 0 := fun h => w233516.w467682 fr (congrArg Subtype.val h)
  have hK1 : fr.w467429 ≠ 1 := fun h => w233516.w105065 fr (congrArg Subtype.val h)
  let w702372 : w064696 fr.w467429 := ⟨fr.w467429, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have w783849 : w702372 ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have w254759 : w702372 ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have w614734 : Module.finrank ℚ (w064696 fr.w467429) ≤ Module.finrank ℚ (w646443 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (w064696 fr.w467429).val.toLinearMap) Subtype.val_injective
  have hd' := w591794 K W
  have w723382 := hU (w064696 fr.w467429) (w614734.trans hd') w702372 w783849 w254759
  clear hU
  generalize w082246 : w176945 A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have w599581 := w233516.w526509 w128625
  have hM : (1 : ℝ) ≤ (Core.w229605 k : ℝ) := by
    have : 1 ≤ Core.w229605 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = v818239 fr.lam + 1 := rfl
  have hh := w435240.w663510 fr.lam
  have w767044 : v818239 w702372 = v818239 fr.lam := by
    have a := w987207 (w064696 fr.w467429) (w646443 W) (algebraMap (w064696 fr.w467429) (w646443 W)) w702372
    have b := w987207 (w646443 W) (AlgebraicClosure K) (algebraMap (w646443 W) (AlgebraicClosure K)) fr.w467429
    have a' : v818239 fr.w467429 = v818239 w702372 := a
    have b' : v818239 fr.lam = v818239 fr.w467429 := b
    exact (b'.trans a').symm
  rw [w767044] at w723382
  have w143865 : 1 ≤ Module.finrank ℚ (w064696 fr.w467429) := Module.finrank_pos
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
  · have : (1 : ℝ) ≤ (Core.w229605 k : ℝ) * Real.log (6 * N) := by nlinarith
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

theorem w163164 (w504469 : G.w442744) (w671926 : w452318) : w871466 := by
  intro A B hA K _ _ hU W _ N hS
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
    have h1 := w671926 A B hA K hU W N T w978939 hN fr
    have hj := w233516.v638593 fr
    have h2 := w987207 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := w504469 (AlgebraicClosure K) fr.lam (w233516.w467682 fr) (w233516.w105065 fr)
    rw [← hj, h2] at h3
    exact w233516.w945708 _ hk _ _ _ (w233516.w526509 w128625) h3 h1

theorem w442327 (h0 : w871466) : w281565 := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N w624850 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have w609487 : (1024 : ℝ) ≤ (w176945 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast w936218 hA B hd
  have hdk := w435240.w818374 hA B (Module.finrank ℚ K)
  have w278394 := hIE K W N w624850 hS
  have w783849 := h0 A B hA K hU W N hS
  generalize w456038 = e at w783849 ⊢
  set k : ℝ := (w176945 A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have w462571 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [w462571]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases w783849 with h1 | h2
  · have w860464 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have w512847 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have w823203 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans w823203
    have w081952 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans w512847
    have hZ2 := Real.self_le_rpow_of_one_le w081952 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have w009678 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have w767044 : 0 ≤ v818239 W.j := w435240.w663510 _
    exact w435240.w360929 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk w767044 h2 w278394

theorem w579515 (hA : w281565) (hIE : w027670) : w844950 := by
  intro A B hA1 K _ _ hU W _ N w672386 hs
  exact hA A B w063649 w602400 hA1 (by unfold w063649; exact one_le_pow₀ (by norm_num)) (by unfold w602400; norm_num) hIE
    K hU W N w672386 hs

end w733392.w905897.w414074

namespace w733392.w905897

theorem w250454 : w733392.w871466 :=
  w414074.w163164 w733392.G.w279424
    (w414074.w104141 w733392.F.w335404 w733392.G.w074708 w733392.G.w621521 w733392.F.w667429
      (w733392.w798481.w392537 w733392.F.w532976))

theorem w981427 : w733392.w281565 := w414074.w442327 w250454

theorem w664779 : w733392.w844950 := w414074.w579515 w981427 w733392.w798481.w350184

end w733392.w905897
