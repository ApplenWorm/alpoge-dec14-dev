import Mathlib
import P.M30578
import P.M51529
import P.M51009
import P.M06559
import P.M40863
import P.M11879
import P.M05613

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w688363

open WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

theorem w505831 (τ : ℂ) (hτ : τ ∈ v017302) (l : ℂ) (w308160 : l ≠ 0) (w239942 : l ≠ 1)
    (hjl : (w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ = w478872 τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), w733392.w556726.w069397 (w364974 (v574918 τ hτ) s hs) (w733392.v150566 l) = w733392.f l := by
  obtain ⟨w763331, -, w368182⟩ := w733392.w556726.w708189 l w308160 w239942
  obtain ⟨hJ1, hJ2, w846345⟩ := w099071.J.w838357.2.1
  have w201861 : w099071.P.w289135 (v574918 τ hτ) = w099071.P.w289135 w763331 := by
    rw [hJ2 w763331 l w368182, hjl, hJ1 (v574918 τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show w478872 (τ / 1) = w478872 τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := w846345 _ _ w201861
  refine ⟨s, hs, ?_⟩
  have w878169 : (w364974 (v574918 τ hτ) s hs).lattice = w763331.lattice := by
    ext z
    rw [w880578]
    constructor
    · intro h
      have : z ∈ (w763331.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (w763331.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (v574918 τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, w694113⟩ := w147027 _ w763331 w878169
  unfold w733392.w556726.w069397
  rw [e2, w694113]
  exact w368182

theorem w322953 (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : w733392.w386165 A B)
    (w042989 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ w042989) (w416359 : ℂ) (b c : ℤ) (w551961 : w416359 ∈ v017302)
    (hq : w416359 ^ 2 + (b : ℂ) * w416359 + (c : ℂ) = 0) (hj0 : w478872 w416359 ∈ w042989) (r : ℂ) (w536650 : r ∈ w042989)
    (w367731 : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ w042989 ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ w733392.w176945 A B d1 ^ w733392.w456038 ∨
        Real.log ‖w478872 w416359‖ ≤ (d1 : ℝ) * ((w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 * Real.log (6 * N))) := by
  have w479127 : w416359 ∈ w042989 := by
    have w199058 : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [w367731]; push_cast; ring
    have e : (2 * w416359 + b - r) * (2 * w416359 + b + r) = 0 := by linear_combination 4 * hq - w199058
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ w042989 := inv_mem (intCast_mem w042989 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : w416359 = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem w536650 (intCast_mem w042989 b)) h2
    · have e' : w416359 = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem w536650) (intCast_mem w042989 b)) h2
  obtain ⟨l, w308160, w239942, hjl, w459039, w781155, w011314, w203289, w717103⟩ := w300893 w042989 hF0 (w478872 w416359) hj0
  obtain ⟨s, hs, w117693⟩ := w505831 w416359 w551961 l w308160 w239942 hjl
  set L := w364974 (v574918 w416359 w551961) s hs with hL
  set κ : ℤ := (3 - b) / 2 with w493070
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have w094685 : ((1 : ℤ) : ℂ) * w416359 ^ 2 + (b : ℂ) * w416359 + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := w099071.J.w492081.2.2.2.1 w416359 1 b c κ w551961 one_ne_zero w094685 hp1 hκ
  rw [w099071.J.w651402] at hlo hhi
  set β : ℂ := w416359 + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have w837512 : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have w833147 : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have w453817 : 0 < g.det := by
    rw [w837512]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have w220496 : w099071.J.v785893 g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (w416359 + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * w416359)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (w416359 + ((κ + b : ℤ) : ℂ)) * (s * w416359) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * w416359)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := w169157 L β g w220496 w453817 hb1 hb2
  have w244009 : β ∈ w459039 := add_mem (w781155 w479127) (intCast_mem w459039 _)
  have w510300 : l ∈ w459039 := w011314
  have w814361 : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < w416359.im from w551961))
  have w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have w557776 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := w495384 w186251 w459039 l β w510300 w244009 w814361 L w117693 w859765 w hw
  set L' := w364974 L β⁻¹ (inv_ne_zero w814361) with hL'
  have w133265 : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [w880578, inv_inv]
  have w102701 : w733392.w556726.U.w711415 L L' (w733392.v150566 l) (w733392.w651222 l) = AddSubgroup.zmultiples (w474454 L l w) := by
    obtain ⟨w081924, w441061, -⟩ := w343570 l L w117693
    apply le_antisymm
    · rw [w733392.w556726.U.w711415, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((w133265 z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show w474454 L l z ∈ AddSubgroup.zmultiples (w474454 L l w)
      rw [e, w081924, w004844 l L w117693, (w441061 _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (w133265 w).2 w557776, rfl⟩
  have w700684 : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ w814361]
  have w310437 : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ w814361]
  have w472461 := w733392.w556726.w094474 l L L' g w117693 w700684 w310437
  rw [w102701] at w472461
  have hao : addOrderOf (w474454 L l w) = g.det.natAbs := by
    rw [← w472461]
    unfold w733392.v121985
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr w453817.ne'
  have w870936 : (N : ℤ) = g.det := Int.natAbs_of_nonneg w453817.le
  set lF : w459039 := ⟨l, w011314⟩ with w826719
  have hst : w733392.w434398 (w733392.w651222 lF) N :=
    w099071.G.w028583 w459039 w203289 lF w308160 w239942 (w474454 L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField w459039 := {}
  have hΔ : (w733392.w651222 lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap w459039 ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, w099071.G.w295766.w038945, (w099071.G.w295766.w469217 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 w239942
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w308160)) (pow_ne_zero _ this) e
  have : (w733392.w651222 lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := w733392.w798481.w817830 A B hA hU w459039 (w733392.w651222 lF) N hst
  have w229152 : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [w229152] at hlo hhi
  refine ⟨Module.finrank ℚ w459039, N, w717103, hN1, ?_, ?_, ?_⟩
  · rw [w870936, w837512]
    exact hhi
  · rw [w870936, w837512]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have w253854 : (w733392.w651222 lF).j = (w733392.w651222 lF).c₄ ^ 3 / (w733392.w651222 lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have w610183 : (((w733392.w651222 lF).j : w459039) : ℂ) = w478872 w416359 := by
        rw [w253854, ← hjl]
        exact (w099071.G.w295766.w898592 (algebraMap w459039 ℂ) lF).symm
      have hli := w434361 w459039 w203289 (w733392.w651222 lF).j
      rw [w610183] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem w330684 (X y C1 P Z C : ℝ) (hy : 0 < y) (w178158 : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (w144009 : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (w821773 : 1 ≤ C)
    (w463900 : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have w846707 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have w404545 : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have w342257 : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination w404545 + w178158
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have w137697 : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [w342257]
    linarith
  have w400802 : t ≤ Z := by
    by_contra h
    push Not at h
    have w038255 : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right w144009 w846707
    have w694113 : C ≤ C * t := le_mul_of_one_le_right (by linarith) w038255
    have w033666 : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← w404545]
  exact pow_le_pow_left₀ w846707 w400802 4

theorem w683869 : w874325 := by
  obtain ⟨-, -, -, -, -, w279962, C1, w513829⟩ := w099071.J.w191729
  refine ⟨1 + 2 * |w279962| + |C1|, by positivity, ?_⟩
  intro A B hA hU w042989 hF0 w416359 b c w551961 hq hj0 hsq
  obtain ⟨r, w536650, w367731⟩ := hsq
  have w579870 : 1 ≤ Module.finrank ℚ w042989 := Module.finrank_pos
  have hKc : 1024 ≤ w733392.w176945 A B (6 * Module.finrank ℚ w042989) := w733392.w936218 hA B (by omega)
  have w833145 : (1 : ℝ) ≤ (w733392.w176945 A B (6 * Module.finrank ℚ w042989) : ℝ) ^ w733392.w456038 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ w733392.w176945 A B (6 * Module.finrank ℚ w042989) by omega))
  set K' : ℝ := (w733392.w176945 A B (6 * Module.finrank ℚ w042989) : ℝ) ^ w733392.w456038 with hK'
  set d0 : ℝ := (Module.finrank ℚ w042989 : ℝ) with w685997
  have w364810 : (1 : ℝ) ≤ d0 := by rw [w685997]; exact_mod_cast w579870
  set C := 1 + 2 * |w279962| + |C1| with hC
  have w821773 : 1 + |C1| ≤ C := by linarith [abs_nonneg w279962]
  have w523108 : 1 + 2 * |w279962| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with w512847
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < w416359.im := w551961
  have w178158 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * w416359.im ^ 2 := by
    have w795422 := congrArg Complex.re hq
    have w588651 := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at w795422 w588651
    have hb : (b : ℝ) = -2 * w416359.re := by
      have e : ((b : ℝ) + 2 * w416359.re) * w416359.im = 0 := by linear_combination w588651
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * w416359.im ^ 2 := by
      push_cast
      rw [hb] at w795422 ⊢
      linear_combination (-4) * w795422
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : w279962 ≤ w416359.im
  · have w463900 := (w513829 w416359 hY).2
    obtain ⟨d1, N, w110546, hN1, hNX, w613879, w869464⟩ :=
      w322953 A B hA hU w042989 hF0 w416359 b c w551961 hq hj0 r w536650 w367731
    have w646106 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have w274378 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast w613879
    have w624816 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans w624816 w646106
    have w854993 : (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast w714134 (by linarith) B w110546) _
    have hK0 : (0 : ℝ) ≤ (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 := pow_nonneg (Nat.cast_nonneg _) _
    rcases w869464 with hc1 | w009678
    · have h1 : (N : ℝ) ≤ (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 := by exact_mod_cast hc1
      have w081952 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ w081952 (by norm_num)
    · have w587115 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := w319880 X hX1
      have w473109 : 0 ≤ (d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 := mul_nonneg (Nat.cast_nonneg _) hK0
      have w223204 : (d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [w685997]; exact_mod_cast w110546) w854993 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans w587115 hq4) w473109
      have w406896 : 2 * Real.pi * w416359.im - C1 ≤
          8 * ((d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans w463900 w009678) h2
        linarith
      have w144009 : 8 * ((d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038) + C ≤ Z := by
        rw [w512847]
        linarith
      exact w330684 X w416359.im C1 _ Z C hy w178158 hX1 w473109 w144009 (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) w406896
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [w178158]
      have : w416359.im ≤ |w279962| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * w416359.im ≤ C := by linarith
      have h3 : 4 * w416359.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have w902090 : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg w279962]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ w902090) (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end w099071.G.w688363

namespace w099071.G

theorem w894098 : w874325 := w688363.w683869

theorem w245799 : w172155 := w404140 w772425 w894098

end w099071.G

