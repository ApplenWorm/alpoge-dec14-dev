import P.M83255
import P.M11848

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959
open w357961.w560388.w574028 (ex)

namespace w122468
variable {F : Type} [Field F] [NumberField F]

theorem w900382 (n : ℤ) : Real.log |(n : ℝ)| ≤ v023688 n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [v023688]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem w061710 (n : ℤ) (h : n ≠ 0) : v023688 n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold v023688; rw [max_eq_right h1]

theorem w139552 (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : v023688 n ≤ B := by
  rw [w061710 n h]; exact hB

theorem w275051 (x : ℤ) (k : ℕ) : v023688 (x ^ k) ≤ k * v023688 x := by
  induction k with
  | zero => simp [v023688]
  | succ k ih =>
    rw [pow_succ]
    have := w291279 (x ^ k) x
    push_cast
    linarith

theorem w108472 (a b c e f : ℤ) : v023688 (a * b * c * e * f) ≤ v023688 a + v023688 b + v023688 c + v023688 e + v023688 f := by
  have := w291279 (a * b * c * e) f
  have := w291279 (a * b * c) e
  have := w291279 (a * b) c
  have := w291279 a b
  linarith

theorem w669037 {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end w122468

open w122468 in
theorem w345739 : w987050 := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, w168457 (x * y) ≤ w168457 x + w168457 y := fun x y => (hL F x y).1
  have w596905 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ w370835 x ∧ w370835 x ≤ finrank ℚ F * w168457 x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have w731096 : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → w370835 (x * y) = w370835 x + w370835 y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, w168457 (n : 𝓞 F) = v023688 n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have w831488 : (1 : ℝ) ≤ w627752 F := w421693 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w367731 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have w421475 : (r : ℝ) ≠ 0 := by positivity
  have w592256 : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ w421475
  have w846707 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have w342257 : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg w846707 (sub_nonneg.mpr w367731)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have w727708 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (w859182 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [w859182]; push_cast; ring
  have hcF : (w288696 (finrank ℚ F) r : ℝ) =
      100 * ((w859182 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [w288696]; push_cast; ring
  have w453659 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have w027008 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (w859182 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have w807921 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have w221876 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have w974015 : (w859182 (finrank ℚ F) : ℝ) ≤ (w859182 (finrank ℚ F) : ℝ) * w627752 F :=
    le_mul_of_one_le_right (by positivity) w831488
  have w522912 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * w627752 F) := by positivity
  have w962780 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * w627752 F := le_mul_of_one_le_right w221876 w831488
  have w288570 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right w807921 hD.le
  have w563586 : (w288696 (finrank ℚ F) r : ℝ) ≤ (w288696 (finrank ℚ F) r : ℝ) * w627752 F := by
    exact le_mul_of_one_le_right (by positivity) w831488
  have w094721 : (0 : ℝ) ≤ w351061.ht X := le_trans (by positivity) hh

  have w564942 : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have w262360 : (0 : ℝ) ≤ w627752 F := by linarith
  have w400209 : (1 : ℝ) ≤ (w859182 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, w718680, w646646⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold w842366.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ w718680))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero w646646 hM1
  have w192586 : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have w063048 : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : w153449 R v574918.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have w622489 : w153449 R v574918.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have w088033 : w153449 R v574918.v034202 = R.φ := rfl
  have w276667 : w153449 R v574918.v604374 = ((R.μ * R.w582664 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have w986238 : (R.w173738 : 𝓞 F) * R.a = R.U * R.a₂ := R.w986238
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [w842366.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550)) * w986238
  have w965372 : w153449 R v574918.w277002 =
      ((R.μ * R.w537118 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have w779527 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.w779527
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [w842366.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550)) * w779527
  have w373904 : v023688 R.M₀ ≤ ((finrank ℚ F : ℝ) + w859182 (finrank ℚ F)) * w627752 F :=
    w139552 _ w646646 (by have := hB.w859674; have := hB.gcd; linarith)
  have w196759 : v023688 R.w537118 ≤ finrank ℚ F * w627752 F := w139552 _ hsa hB.w507729.1
  have lsb : v023688 R.w582664 ≤ finrank ℚ F * w627752 F := w139552 _ w718680 hB.w527512.1
  have w033558 : v023688 R.w173738 ≤ (r : ℝ) ^ 4 * finrank ℚ F * w627752 F := w139552 _ hna hB.w537118.1
  have w340156 : v023688 R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * w627752 F := w139552 _ hnb hB.w582664.1
  have w114116 : v023688 R.w597550 ≤ (r : ℝ) ^ 4 * finrank ℚ F * w627752 F := w139552 _ hnc hB.sc.1
  have w430208 : v023688 R.M₁ ≤ v023688 (R.w537118 ^ r) + v023688 (R.w582664 ^ r) + v023688 R.w173738 + v023688 R.nb + v023688 R.w597550 :=
    w108472 _ _ _ _ _
  have w255972 : v023688 R.μ ≤ v023688 R.M₀ + v023688 R.M₁ := w291279 _ _
  have w607199 := w275051 R.w537118 r
  have w276884 := w275051 R.w582664 r
  have w609534 : (r : ℝ) * v023688 R.w537118 ≤ r * (finrank ℚ F * w627752 F) := mul_le_mul_of_nonneg_left w196759 (by positivity)
  have w321774 : (r : ℝ) * v023688 R.w582664 ≤ r * (finrank ℚ F * w627752 F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : v023688 (R.μ * R.w582664 ^ r * R.w173738 * R.nb * R.w597550) ≤
      v023688 R.μ + v023688 (R.w582664 ^ r) + v023688 R.w173738 + v023688 R.nb + v023688 R.w597550 := w108472 _ _ _ _ _
  have lib : v023688 (R.μ * R.w537118 ^ r * R.w173738 * R.nb * R.w597550) ≤
      v023688 R.μ + v023688 (R.w537118 ^ r) + v023688 R.w173738 + v023688 R.nb + v023688 R.w597550 := w108472 _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + w859182 (finrank ℚ F)) * w627752 F +
      3 * r * finrank ℚ F * w627752 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * w627752 F := ⟨_, rfl⟩
  have w348342 : v023688 (R.μ * R.w582664 ^ r * R.w173738 * R.nb * R.w597550) ≤ K := by rw [hK]; linarith
  have w536539 : v023688 (R.μ * R.w537118 ^ r * R.w173738 * R.nb * R.w597550) ≤ K := by rw [hK]; linarith
  have ha0 : w168457 (w153449 R v574918.v604374) ≤ v023688 (R.μ * R.w582664 ^ r * R.w173738 * R.nb * R.w597550) + w168457 (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.w582664 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [w276667]; exact this
  have w055743 : w168457 (w153449 R v574918.w277002) ≤
      v023688 (R.μ * R.w537118 ^ r * R.w173738 * R.nb * R.w597550) + w168457 ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.w537118 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [w965372]; exact this
  have n746359 : (finrank ℚ F : ℝ) * w168457 (R.a * R.ζ ^ r) ≤ w370835 R.a + finrank ℚ F * (r * w627752 F) := by
    have := mul_le_mul_of_nonneg_left hB.w507729.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (w370835 R.a / finrank ℚ F) = w370835 R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have w523663 : (finrank ℚ F : ℝ) * w168457 ((R.c - R.a) * R.ξ ^ r) ≤
      w370835 (R.c - R.a) + finrank ℚ F * (r * w627752 F) := by
    have := mul_le_mul_of_nonneg_left hB.w527512.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (w370835 (R.c - R.a) / finrank ℚ F) = w370835 (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have w098580 := mul_le_mul_of_nonneg_left ha0 hD.le
  have w209353 := mul_le_mul_of_nonneg_left w055743 hD.le
  have w394732 := mul_le_mul_of_nonneg_left w348342 hD.le
  have w077237 := mul_le_mul_of_nonneg_left w536539 hD.le
  have w027302 := w596905 R.a hB.ha
  have w219439 := w596905 (R.c - R.a) hB.hb
  have w102596 := w596905 R.c R.hc
  have w026888 : w370835 R.a ≤ finrank ℚ F * (w351061.ht X + w627752 F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.w925231 hD.le; linarith [w027302.2]
  have ub : w370835 (R.c - R.a) ≤ finrank ℚ F * (w351061.ht X + w627752 F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.w128421 hD.le; linarith [w219439.2]
  have w916319 : w370835 R.c ≤ finrank ℚ F * (w351061.ht X + w627752 F) := by
    have := mul_le_mul_of_nonneg_left hB.w910061 hD.le; linarith [w102596.2]
  have ta := mul_le_mul_of_nonneg_left w026888 w846707
  have tb := mul_le_mul_of_nonneg_left ub w846707
  have w525304 := mul_le_mul_of_nonneg_left w916319 w846707
  have hU : (∏ j, R.w026888 j ^ ex r j) ≠ 0 := by
    intro h0
    have w986238 : (R.w173738 : 𝓞 F) * R.a = (∏ j, R.w026888 j ^ ex r j) * R.a₂ := R.w986238
    rw [h0, zero_mul] at w986238
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha w986238
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have w779527 : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.w779527
    rw [h0, zero_mul] at w779527
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb w779527
  have hW : (∏ j, R.w916319 j ^ ex r j) ≠ 0 := by
    intro h0
    have w382967 : (R.w597550 : 𝓞 F) * R.c = (∏ j, R.w916319 j ^ ex r j) * R.c₂ := R.w382967
    rw [h0, zero_mul] at w382967
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc w382967
  have hga := w669037 hU
  have hgb := w669037 hV
  have w783857 := w669037 hW
  have w368239 : w370835 R.φ = w370835 (∏ j, R.w026888 j ^ (ex r j - 1)) + w370835 (∏ j, R.ub j ^ (ex r j - 1)) +
      w370835 (∏ j, R.w916319 j ^ (ex r j - 1)) := by
    show w370835 ((∏ j, R.w026888 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.w916319 j ^ (ex r j - 1))) = _
    rw [w731096 _ _ (mul_ne_zero hga hgb) w783857, w731096 _ _ hga hgb]
  have w975141 := hB.w537118.2.2
  have w131807 := hB.w582664.2.2
  have w782478 := hB.sc.2.2
  rw [e2] at w975141 w131807 w782478
  have w570589 := hB.w570589
  have w597550 := hB.w597550
  have w321252 := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨w075764, w686054⟩ : ∃ w075764 : ℝ, w075764 = 2 * K + 2 * r * w627752 F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * w627752 F + 12 * finrank ℚ F + 6) + 3 * w627752 F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (w168457 (w153449 R v574918.v604374) + w168457 (w153449 R v574918.w277002)) +
      finrank ℚ F * (δ * w351061.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * w351061.ht X) -
      finrank ℚ F * w075764 ≤ w370835 R.φ := by
    rw [w686054]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * w627752 F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * w627752 F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right w342257 (by positivity)
  have w511934 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * w627752 F :=
    le_mul_of_one_le_right (by positivity) w831488
  have w844852 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have w915899 : 2 * (w859182 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ w288696 (finrank ℚ F) r := by
    rw [hcF]; linarith
  have w635905 := mul_le_mul_of_nonneg_right w915899 w262360
  have w192554 : w075764 ≤ (w288696 (finrank ℚ F) r : ℝ) * w627752 F := by
    rw [w686054, hK]; linarith
  have w391408 := mul_le_mul_of_nonneg_left w192554 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero w192586 w063048) R.hc
  · rw [w622489]; exact pow_ne_zero _ w192586
  ·
    have h1 : w370835 (w153449 R v574918.c) ≤ v023688 (Algebra.norm ℤ (w153449 R v574918.c)) := w900382 _
    rw [zc, w731096 _ _ (mul_ne_zero w192586 w063048) R.hc] at h1
    have h2 := (w596905 _ (mul_ne_zero w192586 w063048)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (w288696 (finrank ℚ F) r : ℝ) * w627752 F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (w288696 (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : w370835 R.φ ≤ v023688 (Algebra.norm ℤ (w153449 R v574918.v034202)) := by rw [w088033]; exact w900382 _
    rw [w727708]; linarith
  ·
    have h1 : v023688 (Algebra.norm ℤ (w153449 R v574918.v034202)) ≤ finrank ℚ F * w168457 R.φ := by
      rw [w088033]; exact w047811 _
    have h2 : w168457 R.φ ≤ w168457 (∏ j, R.w026888 j ^ (ex r j - 1)) + w168457 (∏ j, R.ub j ^ (ex r j - 1)) +
        w168457 (∏ j, R.w916319 j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.w026888 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.w916319 j ^ (ex r j - 1))
      have := Lmul (∏ j, R.w026888 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show w168457 ((∏ j, R.w026888 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.w916319 j ^ (ex r j - 1))) ≤ _
      linarith
    have w129223 : w168457 (∏ j, R.w026888 j ^ (ex r j - 1)) ≤ w168457 R.a + (r : ℝ) ^ 4 * w627752 F :=
      hB.w537118.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have w889255 : w168457 (∏ j, R.ub j ^ (ex r j - 1)) ≤ w168457 (R.c - R.a) + (r : ℝ) ^ 4 * w627752 F :=
      hB.w582664.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have w153652 : w168457 (∏ j, R.w916319 j ^ (ex r j - 1)) ≤ w168457 R.c + (r : ℝ) ^ 4 * w627752 F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have w597837 : (w288696 (finrank ℚ F) r : ℝ) * w627752 F =
        100 * ((w859182 (finrank ℚ F) : ℝ) * w627752 F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * w627752 F)) +
        100 * ((r : ℝ) ^ 4 * w627752 F) := by rw [hcF]; ring
    have hLE : w627752 F ≤ (w859182 (finrank ℚ F) : ℝ) * w627752 F := le_mul_of_one_le_left w262360 w400209
    have Q : w168457 (∏ j, R.w026888 j ^ (ex r j - 1)) + w168457 (∏ j, R.ub j ^ (ex r j - 1)) +
        w168457 (∏ j, R.w916319 j ^ (ex r j - 1)) ≤ 10 * w351061.ht X := by
      have := hB.w925231; have := hB.w128421; have := hB.w910061
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end w439130.F
