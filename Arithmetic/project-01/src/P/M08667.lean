import Mathlib
import P.M18978
import P.M36469
import P.M47005
import P.M50973
import P.M30833
import P.M30097
import P.M64050

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w295766

open w733392 w733392.w556726 w733392.w556726.w891485

noncomputable section

theorem w567571 : w099071.G.w978434 := by
  intro K _ _ W _ N l w068746 hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, w545927, K1, _, _, w842246, l1, r, w239942, hg, w110546⟩ := w933924 K W N l w068746 hst hN
  have w950397 : v818239 l1 = v818239 l := by
    rw [← w170631 K1 ℂ w842246 l1, w239942, w170631 _ ℂ ι l]
  have hnn : 0 ≤ v818239 l := w704905 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have w795411 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast w110546
  have w751008 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have w587115 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg w751008
  have w744108 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have w911673 := w211922
  have hH : 26 ≤ 3 * v818239 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [w744108]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * v818239 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (w139480 (Module.finrank ℚ K) (v818239 l) N : ℝ) := Nat.le_ceil _
  have w767044 : v750528 l1 Λ.N = 3 * v818239 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [v750528, w950397, w545927]
  generalize hℓ : w139480 (Module.finrank ℚ K) (v818239 l) N = ℓ at hceil ⊢
  have w376187 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have w006114 : 46000 ≤ ℓ := by exact_mod_cast w376187
  have w850987 : 1000 * (Module.finrank ℚ K1 : ℝ) * v750528 l1 Λ.N ≤ ℓ := by
    rw [w767044]; nlinarith
  have w774704 : Height.logHeight (w619250 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ v750528 l1 Λ.N := by
    have := w594063 (ι l) Λ K1 w842246 l1 r w239942 hg
    rw [w767044]; rw [w545927, w950397] at this
    rw [w744108]; linarith
  obtain ⟨F, hF0, w591794, w612022⟩ := w725916 (ι l) Λ ℓ K1 w842246 l1 r w239942 hg w774704 w850987 w006114
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have w196744 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have w455903 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < w407988 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (w591794 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have w706694 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l w068746 ι Λ.L1 Λ.w924319
  have w512847 := w188580 (ι l) Λ (w407988 ℓ) (w445784 ℓ) (w272052 ℓ (by omega)) _ w196744 w455903 w612022 w706694
  rw [w545927] at w512847
  exact w512847.trans (v827238 ℓ (by omega))

theorem w841979 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : w099071.G.w613089 W) (hst : w434398 W N) :
    (N : ℝ) ≤ w063649 * ((Module.finrank ℚ K : ℝ) * (1 + v818239 W.j)) ^ w602400 := by
  obtain ⟨l, w068746⟩ := w457279.w370003 W
  have := w457279.w759478 _ _ _ _ Module.finrank_pos (w457279.w663510 _)
    (w769844 K W l w068746) (w567571 K W N l w068746 hno hst)
  unfold w063649 w602400
  exact this

theorem w486035 : w099071.G.w682457 := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ w063649 := by unfold w063649; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ w602400 := by unfold w602400; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have w609487 : (1024 : ℝ) ≤ (w176945 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast w936218 hA B hd
  have hdk := w733392.F.w435240.w818374 hA B (Module.finrank ℚ K)
  have w278394 := w841979 K W N hno hS
  have w783849 := w733392.w798481.w817830 A B hA hU K W N hS
  generalize w063649 = c at hc w278394 ⊢
  generalize w602400 = κ at hκ w278394 ⊢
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
  · have w767044 : 0 ≤ v818239 W.j := w733392.F.w435240.w663510 _
    exact w733392.F.w435240.w360929 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk w767044 h2 w278394

theorem w724995 : w099071.G.w435054 := by
  intro K _ _ W _ l' w068746
  obtain ⟨w775528, w553929⟩ := w068746
  have e1 : (w733392.w651222 l').c₄ = (↑w775528.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← w553929, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (w733392.w651222 l').Δ = (↑w775528.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← w553929, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑w775528.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end w099071.G.w295766

namespace w099071.G

theorem w469109 : w435054 := w295766.w724995

theorem w377053 : w978434 := w295766.w567571

theorem w774594 : w682457 := w295766.w486035

end w099071.G
