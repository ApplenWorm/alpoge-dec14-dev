import Mathlib
import P.M37629
import P.M40863
import P.M27417

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.J.w451247

open UpperHalfPlane
open scoped MatrixGroups

abbrev v773960 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem w162093 {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : v773960) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem w812958 {A : v773960} (B : v773960) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem w024971 {A : v773960} (B : v773960) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem w261866 (γ : SL(2, ℤ)) {A : v773960} (h : v785893 A) : v785893 ((γ : v773960) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : v773960) * ((γ : v773960) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact w812958 _ hk

theorem w239737 (γ : SL(2, ℤ)) {A : v773960} (h : v785893 A) : v785893 (A * (γ : v773960)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : v773960)) * ((γ⁻¹ : SL(2, ℤ)) : v773960) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact w024971 _ hk

theorem w011905 (N : ℤ) : v785893 (v201174 N) := fun k h => isUnit_of_dvd_one (by simpa [v201174] using h 1 1)

theorem w278657 (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have w143865 : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨w143865.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have w872332 : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast w143865.ne'))
  have w583674 : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact w872332.add_mul_left_left _
  obtain ⟨v, w573381⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ w583674)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val w573381
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have w672845 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := w672845
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end w099071.J.w451247

namespace w099071.J.w451247

open UpperHalfPlane
open scoped MatrixGroups

theorem w148974 (A : v773960) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : v773960) = A := ⟨⟨A, h⟩, rfl⟩

theorem w923095 (g : v773960) (hg : v785893 g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : v773960) * v201174 g.det * (γ : v773960) := by
  set N := g.det with w902749
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [w902749, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨w331914, w528902⟩ := w148974 !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨w656224, w405814⟩ := w148974 !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (w331914 : v773960) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [w528902, Matrix.mul_fin_two]
    exact w162093 (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have w070265 : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, w331914.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [w902749, h]; ring
  have w579870 : 0 < d := by
    rw [w070265] at hN; exact pos_of_mul_pos_right hN he0.le
  have w239323 : v785893 (!![e, b; 0, d] : v773960) := hA ▸ w261866 w331914 hg
  obtain ⟨x, hx⟩ := w278657 e b d w579870 he0 (fun k h1 h2 h3 => w239323 k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨w674276, w591162⟩ := w148974 !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨w742347, w182251⟩ := w148974 !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨w780643, w884442⟩ := w148974 !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨w943200, w898539⟩ := w148974 !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨w809819, w691372⟩ := w148974 !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := w148974 !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (w656224 : v773960) * (w331914 : v773960) = 1 := by
    rw [w405814, w528902, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact w162093 (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (w674276 : v773960) * (w742347 : v773960) = 1 := by
    rw [w591162, w182251, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact w162093 (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : v773960) * (w674276 : v773960) =
      (w780643 : v773960) * ((w943200 : v773960) * v201174 N * (w809819 : v773960) * (T' : v773960)) := by
    rw [w591162, w884442, w898539, w691372, hT', v201174]
    simp only [Matrix.mul_fin_two]
    exact w162093 (by ring) (by linear_combination e * hus + s' * w070265) (by ring)
      (by linear_combination (-u) * w070265)
  refine ⟨w809819 * T' * w742347, w656224 * w780643 * w943200, ?_⟩
  calc g = ((w656224 : v773960) * (w331914 : v773960)) * g * ((w674276 : v773960) * (w742347 : v773960)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (w656224 : v773960) * (((w331914 : v773960) * g) * (w674276 : v773960)) * (w742347 : v773960) := by
        simp only [Matrix.mul_assoc]
    _ = (w656224 : v773960) * ((w780643 : v773960) * ((w943200 : v773960) * v201174 N * (w809819 : v773960) * (T' : v773960))) * (w742347 : v773960) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end w099071.J.w451247

namespace w099071.J.w451247

theorem w771138 {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have w588651 : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [w588651]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem w910180 : w099071.J.w284355 := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := w771138 hτ ha hq
  have w557112 := w651402 a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (w827608 a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (w827608 a b c κ).det ∧
      (w827608 a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, w557112]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [w827608, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have w783849 := hd 0 0; have w254759 := hd 0 1; have w754179 := hd 1 0; have w206190 := hd 1 1
    simp only [w827608, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at w783849 w254759 w754179 w206190
    refine hprim d w754179 ?_ (dvd_neg.mp w254759)
    have := dvd_sub w206190 w783849; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (w827608 a b c κ).det * 4)

end w099071.J.w451247

namespace w099071.J.w451247

open UpperHalfPlane
open scoped MatrixGroups

theorem w343321 {g h : v773960} {z w u : ℂ} (h1 : w626052 g z w) (h2 : w626052 h w u) : w626052 (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem w476929 {g : v773960} {z : ℂ} (hz : 0 < z.im) (w557112 : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at w557112; simp at w557112

theorem w330723 {g : v773960} {z w : ℂ} (hz : 0 < z.im) (h : w626052 g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := w476929 hz h.1.ne'

theorem w940997 {g : v773960} {z w w' : ℂ} (hz : 0 < z.im) (h : w626052 g z w) (h' : w626052 g z w') :
    w = w' := by
  have hd := w330723 hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem w160003 (γ : SL(2, ℤ)) (τ : ℍ) : w626052 (γ : v773960) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : v773960) 1 0 : ℂ) * τ + ((γ : v773960) 1 1 : ℂ) ≠ 0 :=
    w476929 τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem w409873 (N : ℕ) (hN : 0 < N) (τ : ℂ) : w626052 (v201174 N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [w424341]; exact_mod_cast hN, ?_⟩
  simp [v201174]

theorem w772237 {z : ℂ} (hz : z ∈ v017302) : w478872 z = w796585 ⟨z, hz⟩ := by
  unfold w478872; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem w707842 (γ : SL(2, ℤ)) (τ : ℍ) : w796585 (γ • τ) = w796585 τ := (w789446.w076011 γ τ).1

theorem w982816 {g : v773960} (h : v785893 g) : v046139 g = 1 := by
  have hd : ∀ i j, (v046139 g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem w493745 : w099071.J.w719785 := by
  intro g z w hz hM
  set c0 := v046139 g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have w826582 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set w586492 : v773960 := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * w586492 i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have w557112 : g.det = (c0 : ℤ) ^ 2 * w586492.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have w084276 : (c0 : ℤ) ≠ 0 := by exact_mod_cast w826582.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = w586492.det := by
    rw [w557112, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 w084276)]
  have hpos : 0 < w586492.det := by
    have := hM.1; rw [w557112] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : v785893 w586492 := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold v046139
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd w826582 h2
      have w532320 : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero w532320]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have w646646 : w626052 w586492 z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast w826582.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := w099071.J.w451247.w923095 w586492 hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < w586492.det.toNat := by omega
  set τ' : ℍ := ⟨(w586492.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : w626052 (γ : v773960) z τ := w160003 γ ⟨z, hz⟩
  have h2 : w626052 (v201174 w586492.det) (τ : ℂ) τ' := by
    have := w409873 _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := w343321 (w343321 h1 h2) (w160003 γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := w940997 hz w646646 h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [w772237 hz, w707842]
  · rw [hw, w018188, w707842]

end w099071.J.w451247

namespace w099071.J.w451247

open UpperHalfPlane
open scoped MatrixGroups

theorem w743800 {N : ℕ} {x y : ℂ} (h : w528275 N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (w099071.w684496 x y)
  · exact h0

theorem w471481 (γ : SL(2, ℤ)) (τ : ℍ) : w626052 ((γ⁻¹ : SL(2, ℤ)) : v773960) ((γ • τ : ℍ) : ℂ) τ := by
  have := w160003 γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem w796325 (w300559 : w099071.P.w740084) : w099071.J.w387937 := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := w743800 ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨w674276, h1⟩ := w300559 τ ⟨z, hz⟩ (by rw [← hx, w772237 hz])
  obtain ⟨w780643, h2⟩ := w300559 τ' ⟨w, hw⟩ (by rw [← hy, w772237 hw])
  refine ⟨(w780643 : v773960) * (v201174 N * ((w674276⁻¹ : SL(2, ℤ)) : v773960)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact w239737 _ (w261866 _ (w011905 _))
  · rw [Matrix.det_mul, Matrix.det_mul, w780643.prop, (w674276⁻¹).prop, w424341]; ring
  · have a1 := w471481 w674276 τ
    rw [← h1] at a1
    have a2 := w409873 N hN τ; rw [← hτ'] at a2
    have a3 := w160003 w780643 τ'; rw [← h2] at a3
    exact w343321 (w343321 a1 a2) a3

theorem w359345 : w099071.J.w446259 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := w743800 ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, w707842]
  · rw [hx, w707842]

theorem w368777 (w300559 : w099071.P.w740084) : w099071.J.w433064 := by
  intro N M x y w ⟨τ, w565506, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := w743800 ⟨τ, w565506, h1, hx, hy⟩
  have hM := w743800 ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := w300559 w565506 σ (by rw [← hy, ← hy'])
  have a1 := w409873 N hN τ; rw [← h1] at a1
  have a2 := w160003 γ w565506; rw [← hγ] at a2
  have a3 := w409873 M hM σ; rw [← h2] at a3
  have := w493745 _ _ _ τ.im_pos (w343321 (w343321 a1 a2) a3)
  rw [w018188, w018188, ← hx, ← hw] at this
  exact ⟨_, this⟩

def w483981 (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem w257793 {g : v773960} {σ τ : ℂ} (hτ : 0 < τ.im) (h : w626052 g σ τ) (hq : w483981 σ) : w483981 τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have w557112 : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have w674330 := congrArg Complex.im hE; simp at w674330
  have hB : B = 0 := by
    rcases w674330 with w674330 | w674330
    · exact_mod_cast w674330
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at w557112
  have h0 : g.det ^ 2 * a = 0 := by simpa using w557112
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem w830416 (x : ℂ) : w974330 x ↔ ∃ τ : ℍ, w483981 τ ∧ x = w796585 τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem w663238 (w300559 : w099071.P.w740084) {σ τ : ℍ} (h : w796585 σ = w796585 τ) (hq : w483981 σ) : w483981 τ := by
  obtain ⟨γ, hγ⟩ := w300559 σ τ h
  have := w160003 γ σ; rw [← hγ] at this
  exact w257793 τ.im_pos this hq

theorem w031096 (w300559 : w099071.P.w740084) : w099071.J.w834119 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := w743800 ⟨τ, τ', hτ', hx, hy⟩
  rw [w830416, w830416]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have w087246 := w663238 w300559 (hσ.symm.trans hx) hq
    have a1 := w409873 N hN τ; rw [← hτ'] at a1
    exact ⟨τ', w257793 τ'.im_pos a1 w087246, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have w087246 := w663238 w300559 (hσ.symm.trans hy) hq
    have a1 : w626052 (!![1, 0; 0, (N : ℤ)] : v773960) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, w257793 τ.im_pos a1 w087246, hx⟩

end w099071.J.w451247

namespace w099071.J.w451247

open UpperHalfPlane
open scoped MatrixGroups

theorem v807680 {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have w532320 : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero w532320]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem w957400 {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact v807680 hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem w975320 (w300559 : w099071.P.w740084) : w099071.J.w935334 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := w957400 (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := w910180 τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := w493745 _ _ _ τ.im_pos h1
    rw [w982816 h2, Nat.cast_one, one_pow, Int.ediv_one, w018188, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((w827608 a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have w911673 : (2 : ℤ) ≤ (w827608 a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := w300559 τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := w409873 N hN τ; rw [← hτ'] at a1
    have a2 := w160003 γ τ'; rw [← hγ] at a2
    have a3 := w343321 a1 a2
    have hP : v785893 ((γ : v773960) * v201174 N) := w261866 _ (w011905 _)
    have w557112 : ((γ : v773960) * v201174 N).det = N := by rw [Matrix.det_mul, γ.prop, w424341, one_mul]
    set hm := (γ : v773960) * v201174 N
    have e := a3.2
    rw [w830416]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have w674330 := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at w674330
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp w674330 with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at w557112
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at w557112 <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem w517889 {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem w133554 {L L' : PeriodPair} (h : L.lattice = L'.lattice) : w099071.P.w289135 L = w099071.P.w289135 L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold w099071.P.w289135 PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem w136993 (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem w026040 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem w205099 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (w026040 L)]; simp)
  norm_num at this

theorem w540446 (w233372 : w099071.P.w732384) : w099071.J.w446355 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, w517889 τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [w233372.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, w018188, hx]
    · rintro ⟨n, hn⟩
      have w674330 := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at w674330
      rcases mul_eq_zero.mp w674330.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', w119982, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        w099071.P.w289135 L' = w099071.P.w289135 L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, w694113⟩ := w136993 L
        refine ⟨L', w694113, w133554 w694113, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => w205099 L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (w205099 L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := w026040 L'
    have w310437 : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (w119982 ▸ L'.ω₁_mem_lattice); rw [← w119982] at m1
    have w066881 := hmul _ (w119982 ▸ L'.ω₂_mem_lattice); rw [← w119982] at w066881
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp w066881
    set τ := L'.ω₂ / L'.ω₁
    rw [w310437] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, w233372.1 L' hpos]; rfl

end w099071.J.w451247

namespace w099071.J

theorem w244056 : w291593 := w451247.w923095
theorem w549083 : w719785 := w451247.w493745
theorem w306484 : w387937 := w451247.w796325 w851056
theorem w568387 : w071353 := ⟨w549083, w306484⟩
theorem w744148 : w446259 := w451247.w359345
theorem w491538 : w433064 := w451247.w368777 w851056
theorem w546346 : w834119 := w451247.w031096 w851056
theorem w324292 : w684487 := ⟨w744148, w491538, w546346⟩
theorem w233650 : w284355 := w451247.w910180
theorem w128835 : w935334 := w451247.w975320 w851056
theorem w346536 : w446355 := w451247.w540446 w714718
theorem w078363 : w436525 := ⟨w233650, w128835, w346536⟩
theorem w492081 : w314734 := ⟨w244056, w568387, w324292, w078363⟩

end w099071.J
