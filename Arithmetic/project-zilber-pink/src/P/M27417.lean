import Mathlib
import P.M08777
import P.M52144

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.J.w318337

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem w406676 : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, w733392.w556726.w379089.w812639]
    ring
  · rw [w733392.w556726.w379089.w812639]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem w823659 (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (w733392.w556726.w379089.w951001 1 τ h).g₂ ^ 3 - 27 * (w733392.w556726.w379089.w951001 1 τ h).g₃ ^ 2 ≠ 0 ∧
      w099071.P.w289135 (w733392.w556726.w379089.w951001 1 τ h) = w099071.w796585 τ := by
  obtain ⟨hα, hβ⟩ := w406676
  set α : ℂ := 60 * (2 * riemannZeta 4) with w283081
  set β : ℂ := 140 * (2 * riemannZeta 6) with w499597
  have hG := w733392.w556726.w215398 (w733392.w556726.w379089.w951001 1 τ h) τ rfl rfl
  have hA : (w733392.w556726.w379089.w951001 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, w283081]
    ring
  have hB : (w733392.w556726.w379089.w951001 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, w499597]
    ring
  have w911673 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * w911673
  have w579870 : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact w579870, ?_⟩
  rw [w099071.P.w289135, hA, hB, hd, w099071.w796585, div_eq_div_iff w579870 hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem w415417 (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      w099071.P.w289135 L' = w099071.P.w289135 L := by
  obtain ⟨e2, w694113⟩ := w733392.w556726.w175701 L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, w694113]; ring, ?_⟩
  rw [w099071.P.w289135, w099071.P.w289135, e2, w694113,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem w911755 (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ w099071.P.w289135 L = w099071.w478872 (L.ω₂ / L.ω₁) := by
  have h1 := w733392.w556726.w379089.w576296 L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := w823659 τ hτ
  obtain ⟨sd, sj⟩ := w415417 (w733392.w556726.w379089.w951001 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (w099071.w018188 τ).symm

theorem w147027 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, w733392.w556726.w379089.w796638 L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, w733392.w556726.w379089.w796638 L L' h]

theorem w176771 (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := w733392.w556726.w379089.v141849 L
  obtain ⟨e2, w694113⟩ := w147027 L L' hL.symm
  rw [e2, w694113]
  exact (w911755 L' hpos).1

theorem w313967 (L : PeriodPair) (l : ℂ) (h : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) :
    w099071.P.w289135 L = (w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ := by
  rw [← w733392.w556726.U.w777413 L l h]
  have hc : (w733392.w556726.U.w745393 L (w733392.v150566 l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, w733392.w556726.U.w745393]
    ring
  have hD : (w733392.w556726.U.w745393 L (w733392.v150566 l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, w733392.w556726.U.w745393]
    ring
  rw [hc, hD, w099071.P.w289135]
  ring

theorem w980570 (L L' : PeriodPair) (hj : w099071.P.w289135 L = w099071.P.w289135 L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, w831488, hpos⟩ := w733392.w556726.w379089.v141849 L
  obtain ⟨e2, w694113⟩ := w147027 L L1 w831488.symm
  have hA := w176771 L1
  have ha := w176771 L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [w099071.P.w289135, w099071.P.w289135, e2, w694113, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, w344415, w874173⟩ := w733392.w556726.w379089.w289857 _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, w207706⟩ := w733392.w556726.w175701 L1 (w733392.w556726.w379089.w951001 _ _ hp) s hs rfl rfl
  have w119982 : (w733392.w556726.w379089.w951001 _ _ hp).lattice = L'.lattice :=
    w099071.J.w056848 _ L' (by rw [f2, w344415]) (by rw [w207706, w874173])
  refine ⟨s, hs, ?_⟩
  rw [← w119982, ← w831488]
  have w428092 : (w733392.w556726.w379089.w951001 _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [w428092, Submodule.map_coe]
  rfl

theorem w609855 (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at w588651
  have ha : a = 0 := by
    rcases mul_eq_zero.mp w588651 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem w594963 : w099071.P.w740084 := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := w980570 (w733392.w556726.w379089.w951001 1 τ hτ)
    (w733392.w556726.w379089.w951001 1 τ' hτ') (by rw [(w823659 τ hτ).2, (w823659 τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((w733392.w556726.w379089.w951001 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have w066881 : (τ' : ℂ) ∈ (fun z => s * z) '' ((w733392.w556726.w379089.w951001 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have w894543 : s ∈ ((w733392.w556726.w379089.w951001 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have w258653 : s * (τ : ℂ) ∈ ((w733392.w556726.w379089.w951001 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨w838305, hx2, e2⟩ := w066881
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, w098450⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨w197437, n1, h3⟩ := PeriodPair.mem_lattice.mp w894543
  obtain ⟨w934913, w570428, h4⟩ := PeriodPair.mem_lattice.mp w258653
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = w838305 at w098450
  change (w197437 : ℂ) * 1 + n1 * τ' = s at h3
  change (w934913 : ℂ) * 1 + w570428 * τ' = s * τ at h4
  have w926895 : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← w098450, mul_one]
  have w674330 := w609855 τ' (a := r * n1 + t * w570428 - 1) (b := r * w197437 + t * w934913) (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have w399631 := w609855 τ' (a := p * n1 + q * w570428) (b := p * w197437 + q * w934913 - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + w926895)
  have w557112 : (t * p - r * q) * (w570428 * w197437 - w934913 * n1) = 1 := by
    have ha : r * n1 + t * w570428 = 1 := by linarith [w674330.1]
    have hb : r * w197437 + t * w934913 = 0 := w674330.2
    have hc : p * n1 + q * w570428 = 0 := w399631.1
    have hd : p * w197437 + q * w934913 = 1 := by linarith [w399631.2]
    linear_combination (p * w197437 + q * w934913) * ha + hd - (r * w197437 + t * w934913) * hc
  have w527694 : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one w557112
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * w926895 - ((p : ℂ) + q * τ) * E2
  have w510593 := congrArg Complex.re key
  have w406745 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at w510593 w406745
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * w406745 - (q : ℝ) * τ.im * w510593
  have w460799 : t * p - r * q = 1 := by
    rcases w527694 with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at w926895
    exact zero_ne_one w926895
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact w460799⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem w404188 : w099071.P.w732384 :=
  ⟨fun L h => (w911755 L h).2, w313967, w980570⟩

end

end w099071.J.w318337

namespace w099071.J

theorem w714718 : w099071.P.w732384 := w318337.w404188

theorem w851056 : w099071.P.w740084 := w318337.w594963

theorem w838357 : w099071.P.w710860 := ⟨w056848, w714718, w851056⟩

end w099071.J
