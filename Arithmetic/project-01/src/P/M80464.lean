import Mathlib
import P.M98368
import P.M56658
import P.M58626

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P
namespace w262007

open Polynomial Filter Topology

noncomputable section

theorem w882070 {u : v129527} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem w247288 (n : ℕ) (hn : n ≠ 0) : (n : v129527) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem w128752 (f : v129527) : w444202 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : w400965) = ((g : ℂ → ℂ) : w400965)
  congr 1
  funext t
  simp

theorem w439969 (h0 : v132881) (e e' : ℕ+) : (w444202 e').comp (w444202 e) = w444202 (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem w649084 (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have w432456 : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root w432456, h1]
    omega

theorem w705404 (h0 : v132881) (h1 : w047994) (ν : ℕ) :
    ∀ (F : v129527[X]) (w253539 : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity w253539 = ν → 0 < ν →
      ∃ (e : ℕ+) (y : v129527), ev y = w253539 ∧ (F.map (w444202 e)).IsRoot y := by
  classical
  have : IsDomain v129527 := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F w253539 hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity w253539 = 1 := by
    rw [← iterate_derivative_map, w649084 _ _ _ (by omega), hν]
    omega
  obtain ⟨w223984, hy1, hr1⟩ := h1 _ w253539 hd
  obtain ⟨G, hG⟩ : ∃ G : v129527[X], G = taylor w223984 F := ⟨_, rfl⟩
  have w806233 : G.map ev = taylor w253539 (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have w736210 : taylor w253539 (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have w592256 : (taylor w253539 (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have w683462 : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [w806233]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have w868467 : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [w806233, ← w592256]; exact trailingCoeff_nonzero_iff_nonzero.mpr w736210
    rwa [coeff_map] at h2
  have w350689 : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval w223984 = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (w247288 _ (Nat.factorial_ne_zero _))
  by_cases w783849 : G.coeff 0 = 0
  · refine ⟨1, w223984, hy1, ?_⟩
    have hm : F.map (w444202 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext w128752
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact w783849
  choose! k u hu hku using h0.2.1
  have w753407 : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, w783849⟩
  obtain ⟨w702372, w427329, w159613⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, w753407⟩
  have w308160 : w702372 < ν := Finset.mem_range.mp (Finset.mem_filter.mp w427329).1
  have w191378 : G.coeff w702372 ≠ 0 := (Finset.mem_filter.mp w427329).2
  obtain ⟨p, u0, hu0, w779765, w269587⟩ : ∃ (p : ℕ) (u0 : v129527), IsUnit u0 ∧ G.coeff w702372 = w055576 ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - w702372) := by
    refine ⟨k (G.coeff w702372), u (G.coeff w702372), hu _ w191378, hku _ w191378, ?_⟩
    intro l hl w789970
    have h := w159613 l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, w789970⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - w702372))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := w683462 w702372 w308160
      rw [w779765, h, pow_zero, one_mul] at h3
      exact w882070 hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - w702372 := ⟨⟨ν - w702372, by omega⟩, rfl⟩
  have w245791 : ∀ l, ∃ c : v129527, w055576 ^ (p * ν) * c = w444202 e (G.coeff l) * w055576 ^ (p * l) := by
    intro l
    by_cases w789970 : G.coeff l = 0
    · exact ⟨0, by rw [w789970, map_zero, mul_zero, zero_mul]⟩
    by_cases w705361 : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le w705361
      exact ⟨w444202 e (G.coeff (ν + d)) * w055576 ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := w269587 l hl w789970
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - w702372) + p * l := Nat.add_le_add_right hm _
          _ = (ν - w702372) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨w055576 ^ d * w444202 e (u (G.coeff l)), ?_⟩
      have hgl := hku _ w789970
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, w462943, ← pow_mul]
      calc w055576 ^ (p * ν) * (w055576 ^ d * w444202 e (u (G.coeff l)))
          = w055576 ^ (p * ν + d) * w444202 e (u (G.coeff l)) := by ring
        _ = w055576 ^ ((e : ℕ) * k (G.coeff l) + p * l) * w444202 e (u (G.coeff l)) := by rw [← hd]
        _ = w055576 ^ ((e : ℕ) * k (G.coeff l)) * w444202 e (u (G.coeff l)) * w055576 ^ (p * l) := by ring
  choose c hc using w245791
  have htne : ∀ n : ℕ, w055576 ^ n ≠ 0 := fun n => pow_ne_zero n w660975
  have w512783 : c ν = w444202 e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (w444202 e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have w021132 : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [w350689, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have w745877 : c w702372 = w444202 e u0 := by
    have h2 := hc w702372
    rw [w779765, map_mul, map_pow, w462943, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * w702372 = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel w308160.le]
    have h4 : w055576 ^ (p * ν) * c w702372 = w055576 ^ (p * ν) * w444202 e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : w055576 ^ (p * ν) * c (ν + d + 1) =
        w055576 ^ (p * ν) * (w444202 e (G.coeff (ν + d + 1)) * w055576 ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, w921244,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have w196137 : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : v129527[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have w069535 : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (w196137 l (by omega)).symm
  have w403411 : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, w069535]
  have w183252 : (H.map ev).coeff ν ≠ 0 := by rw [w403411, w512783, w155939]; exact w868467
  have w106855 : H.map ev ≠ 0 := fun h => w183252 (by rw [h, coeff_zero])
  have w795580 : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [w403411]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero w183252
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree w106855, w795580]; exact_mod_cast hpos.ne')
  have w155656 : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos w106855).mpr hz
  have w930122 : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff w106855).mp hcon
    have w190203 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact w106855 hq
    have w146431 : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) w190203, natDegree_pow,
        natDegree_X_sub_C, w795580] at h2
      omega
    have w869241 : q.coeff 0 ≠ 0 := fun h => w190203 (by rw [eq_C_of_natDegree_eq_zero w146431, h, C_0])
    rw [eq_C_of_natDegree_eq_zero w146431, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have w009678 := congrArg (fun P => P.coeff w702372) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 w009678
    rw [w403411, w021132, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have w333658 : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h w869241
    rw [w403411, w745877, w155939, w333658, neg_zero, zero_pow (by omega : ν - w702372 ≠ 0), zero_mul,
      zero_mul] at w009678
    exact w882070 hu0 w009678
  obtain ⟨e', y2, hy2, w367731⟩ := ih _ w930122 H z w106855 rfl w155656
  refine ⟨e' * e, w444202 e' (w444202 e w223984) + w055576 ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, w921244, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, w155939, w155939, hy1]
  have w729139 : (G.map ((w444202 e').comp (w444202 e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (w444202 e').comp (w444202 e)) (p := G)
    omega
  have w055025 : (H.map (w444202 e')).natDegree < N := by
    have h2 := natDegree_map_le (f := w444202 e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [w069535]
      exact w196137 l hl
    omega
  have key : (G.map ((w444202 e').comp (w444202 e))).eval (w055576 ^ (p * e') * y2) = 0 := by
    have w199058 := w367731
    rw [IsRoot.def, eval_eq_sum_range' w055025] at w199058
    rw [eval_eq_sum_range' w729139]
    calc ∑ i ∈ Finset.range N, (G.map ((w444202 e').comp (w444202 e))).coeff i * (w055576 ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, w444202 e' (w055576 ^ (p * ν)) * ((H.map (w444202 e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, w069535, RingHom.comp_apply]
          have hci := congrArg (w444202 e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [w462943] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = w444202 e' (w055576 ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (w444202 e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [w199058, mul_zero]
  rw [← w439969 h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem w286380 (h0 : v132881) (h1 : w047994) : w842116 := by
  intro F w253539 hF hr
  exact w705404 h0 h1 _ F w253539 hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end w262007

theorem w844694 : w842116 := w262007.w286380 w423271 w386771

end w099071.P
