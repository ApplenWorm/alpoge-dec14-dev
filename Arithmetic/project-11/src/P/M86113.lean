import P.M22802
import P.M64882
import P.M93981

section

noncomputable section

namespace w403962.w525494

open _root_.NumberField Module
open w357961.w560388.w574028 (ex)

private theorem w024461 {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    w439130.v023688 n ≤ B :=
  (w269138 n hn).trans_le h

private theorem w961358 (a b c e f : ℤ) :
    w439130.v023688 (a * b * c * e * f) ≤ w439130.v023688 a + w439130.v023688 b + w439130.v023688 c + w439130.v023688 e + w439130.v023688 f := by
  linarith [w939210 (a * b * c * e) f, w939210 (a * b * c) e, w939210 (a * b)
      c,
    w939210 a b]

private theorem w937564 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem w413773 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : w703012 F r) (hR : R.v798222 X)
    (w328243 : δ * w351061.ht X - (7 * finrank ℚ F + 5) ≤ w351061.ht X - w351061.w647290 X)
    (w619423 : (w316249 (finrank ℚ F) r : ℝ) * w439130.v896959.w627752 F ≤ w351061.ht X) :
    w153449 R w439130.v896959.v574918.c ≠ 0 ∧ w153449 R w439130.v896959.v574918.m ≠ 0 ∧
      finrank ℚ F * (w351061.ht X - w316249 (finrank ℚ F) r * w439130.v896959.w627752 F) ≤
        w439130.v023688 (Algebra.norm ℤ (w153449 R w439130.v896959.v574918.c)) ∧
      finrank ℚ F * (w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v604374) + w439130.v896959.w168457 (w153449 R
          w439130.v896959.v574918.w277002) + w351061.ht X * (δ - 6 / r) -
          w316249 (finrank ℚ F) r * w439130.v896959.w627752 F) ≤ w439130.v023688 (Algebra.norm ℤ (w153449 R
              w439130.v896959.v574918.v034202)) ∧
      w439130.v023688 (Algebra.norm ℤ (w153449 R w439130.v896959.v574918.v034202)) ≤ 10 * finrank ℚ F * w351061.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, w718680, w140021⟩ := R.hn
  have hL : 1 ≤ w439130.v896959.w627752 F := w604207 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have w889340 : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have w376357 : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have w807921 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have w999239 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (w859182 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [w859182]
  have hC : (w316249 (finrank ℚ F) r : ℝ) =
      100 * ((w859182 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [w316249]
  have w878237 : (r : ℝ) * (finrank ℚ F * w439130.v896959.w627752 F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      w439130.v896959.w627752 F) :=
    mul_le_mul_of_nonneg_right w807921 (by positivity)
  have w645158 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * w439130.v896959.w627752 F := le_mul_of_one_le_right
      (by positivity) hL
  have w718289 : (finrank ℚ F : ℝ) ≤ finrank ℚ F * w439130.v896959.w627752 F := le_mul_of_one_le_right
      (by positivity) hL
  have w793016 : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * w439130.v896959.w627752 F) := by positivity
  have w975158 : (r : ℝ) * w439130.v896959.w627752 F ≤ (r : ℝ) ^ 4 * w439130.v896959.w627752 F :=
      mul_le_mul_of_nonneg_right w807921 (by positivity)
  have w844500 : 100 * ((finrank ℚ F : ℝ) + 1) * w439130.v896959.w627752 F ≤ w859182 (finrank ℚ F) *
      w439130.v896959.w627752 F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have w686387 : (w316249 (finrank ℚ F) r : ℝ) * w439130.v896959.w627752 F = 100 * (w859182 (finrank ℚ
      F) * w439130.v896959.w627752 F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * w439130.v896959.w627752 F)) + 100 * ((r : ℝ) ^ 4 *
          w439130.v896959.w627752 F) := by
    rw [hC]; ring
  have hM₁ : R.w341417 ≠ 0 := by
    simp only [w703012.w341417]; positivity
  have hμ : (R.v563462 : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero w140021 hM₁)
  have w724914 : (R.v563462 : 𝓞 F) * R.w341417 ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : w153449 R w439130.v896959.v574918.c = (R.v563462 : 𝓞 F) * R.w341417 * R.c := rfl
  have w276667 : w153449 R w439130.v896959.v574918.v604374 =
      ((R.v563462 * R.w582664 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have w986238 : (R.w173738 : 𝓞 F) * R.a = R.w498055 * R.a₂ := R.w986238
    change (R.v563462 : 𝓞 F) * R.w498055 * R.w788553 = _
    simp only [w703012.w788553]; push_cast
    linear_combination (-((R.v563462 : 𝓞 F) * R.ζ ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550)) * w986238
  have w965372 : w153449 R w439130.v896959.v574918.w277002 =
      ((R.v563462 * R.w537118 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have w779527 : (R.nb : 𝓞 F) * (R.c - R.a) = R.w131230 * R.b₂ := R.w779527
    change (R.v563462 : 𝓞 F) * R.w131230 * R.w868477 = _
    simp only [w703012.w868477]; push_cast
    linear_combination (-((R.v563462 : 𝓞 F) * R.ξ ^ r * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550)) * w779527
  have w842044 : w439130.v023688 R.M₀ ≤ ((finrank ℚ F : ℝ) + w859182 (finrank ℚ F)) * w439130.v896959.w627752
      F :=
    w024461 w140021 (by linarith [hR.w859674, hR.gcd])
  have w196759 := w024461 hsa hR.w507729.1
  have lsb := w024461 w718680 hR.w527512.1
  have w033558 := w024461 hna hR.w537118.1
  have w340156 := w024461 hnb hR.w582664.1
  have w114116 := w024461 hnc hR.sc.1
  have w609534 := mul_le_mul_of_nonneg_left w196759 (Nat.cast_nonneg r)
  have w321774 := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have w255972 : w439130.v023688 R.v563462 ≤
      w439130.v023688 R.M₀ + w439130.v023688 (R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb * R.w597550) :=
    w939210 _ _
  have w524063 := w961358 (R.w537118 ^ r) (R.w582664 ^ r) R.w173738 R.nb R.w597550
  have w607199 := w275051 R.w537118 r
  have w276884 := w275051 R.w582664 r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + w859182 (finrank ℚ F)) * w439130.v896959.w627752
      F +
      3 * r * finrank ℚ F * w439130.v896959.w627752 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          w439130.v896959.w627752 F := ⟨_, rfl⟩
  have w490593 : w439130.v023688 (R.v563462 * R.w582664 ^ r * R.w173738 * R.nb * R.w597550) ≤ K := by
    have := w961358 R.v563462 (R.w582664 ^ r) R.w173738 R.nb R.w597550
    linarith
  have w702044 : w439130.v023688 (R.v563462 * R.w537118 ^ r * R.w173738 * R.nb * R.w597550) ≤ K := by
    have := w961358 R.v563462 (R.w537118 ^ r) R.w173738 R.nb R.w597550
    linarith
  have ha₀ : w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v604374) ≤ K + w439130.v896959.w168457 (R.a * R.ζ ^ r) := by
    rw [w276667]; linarith [w137327 ((R.v563462 * R.w582664 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), w337652 (F := F) (R.v563462 * R.w582664 ^ r * R.w173738 * R.nb * R.w597550)]
  have hb₀ : w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.w277002) ≤ K + w439130.v896959.w168457 ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [w965372]; linarith [w137327 ((R.v563462 * R.w537118 ^ r * R.w173738 * R.nb * R.w597550 : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), w337652 (F := F) (R.v563462 * R.w537118 ^ r * R.w173738 * R.nb * R.w597550)]
  have w579870 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have n746359 : (finrank ℚ F : ℝ) * w439130.v896959.w168457 (R.a * R.ζ ^ r) ≤ w370835 R.a + finrank ℚ F * (r *
      w439130.v896959.w627752 F) := by
    have := mul_le_mul_of_nonneg_left hR.w507729.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ w579870] at this
  have w523663 : (finrank ℚ F : ℝ) * w439130.v896959.w168457 ((R.c - R.a) * R.ξ ^ r) ≤
      w370835 (R.c - R.a) + finrank ℚ F * (r * w439130.v896959.w627752 F) := by
    have := mul_le_mul_of_nonneg_left hR.w527512.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ w579870] at this
  have w026888 : w370835 R.a ≤ finrank ℚ F * (w351061.ht X + w439130.v896959.w627752 F + (3 * finrank ℚ F +
      1)) :=
    (w408138 _ hR.ha).2.trans (by gcongr; exact hR.w925231)
  have ub : w370835 (R.c - R.a) ≤
      finrank ℚ F * (w351061.ht X + w439130.v896959.w627752 F + (3 * finrank ℚ F + 1) + 1) :=
    (w408138 _ hR.hb).2.trans (by gcongr; exact hR.w128421)
  have w916319 : w370835 R.c ≤ finrank ℚ F * (w351061.ht X + w439130.v896959.w627752 F) :=
    (w408138 _ R.hc).2.trans (by gcongr; exact hR.w910061)
  have hU : R.w498055 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [w703012.w498055, ← R.w986238]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.w131230 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [w703012.w131230, ← R.w779527]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.v261386 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [w703012.v261386, ← R.w382967]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := w937564 hU
  have hgb := w937564 hV
  have w783857 := w937564 hW
  have hφ : w370835 R.w793836 = w370835 (∏ j, R.w026888 j ^ (ex r j - 1)) +
      w370835 (∏ j, R.ub j ^ (ex r j - 1)) + w370835 (∏ j, R.w916319 j ^ (ex r j - 1)) := by
    rw [w703012.w793836, w509958 _ _ (mul_ne_zero hga hgb) w783857,
      w509958 _ _ hga hgb]
  have hψ : w153449 R w439130.v896959.v574918.v034202 = R.w793836 := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero w724914 R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := w900382 (Algebra.norm ℤ (w153449 R w439130.v896959.v574918.c))
    change w370835 _ ≤ _ at h1
    rw [zc, w509958 _ _ w724914 R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ w316249 (finrank ℚ F) r * w439130.v896959.w627752 F :=
        by linarith
    linarith [(w408138 _ w724914).1, hR.w597550, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := w900382 (Algebra.norm ℤ (w153449 R w439130.v896959.v574918.v034202))
    change w370835 _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have w975141 := hR.w537118.2.2
    have w131807 := hR.w582664.2.2
    have w782478 := hR.sc.2.2
    rw [div_eq_mul_inv] at w975141 w131807 w782478 ⊢
    generalize (r : ℝ)⁻¹ = t at w975141 w131807 w782478 w889340 w376357 ⊢
    have w062432 := hR.w570589
    have w182734 := hR.w597550
    have w381585 := mul_le_mul_of_nonneg_left w328243 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have w811387 := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have w381785 := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left w026888 w376357
    have tb := mul_le_mul_of_nonneg_left ub w376357
    have w525304 := mul_le_mul_of_nonneg_left w916319 w376357
    obtain ⟨w075764, w686054⟩ : ∃ w075764 : ℝ, w075764 = 2 * K + 2 * r * w439130.v896959.w627752 F + 10 * finrank ℚ F +
        6 +
        t * (6 * w439130.v896959.w627752 F + 12 * finrank ℚ F + 6) + 3 * w439130.v896959.w627752 F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (w439130.v896959.w168457 (w153449 R w439130.v896959.v574918.v604374) + w439130.v896959.w168457
        (w153449 R w439130.v896959.v574918.w277002)) +
        finrank ℚ F * (δ * w351061.ht X) - 6 * t * (finrank ℚ F * w351061.ht X) -
        finrank ℚ F * w075764 ≤ w370835 R.w793836 := by
      rw [w686054]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * w439130.v896959.w627752 F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 w889340) (by positivity)
    have w511934 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * w439130.v896959.w627752 F :=
      le_mul_of_one_le_right (by positivity) hL
    have w473343 : w075764 ≤ w316249 (finrank ℚ F) r * w439130.v896959.w627752 F := by
      rw [w686054, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left w473343 (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : w439130.v023688 (Algebra.norm ℤ (w153449 R w439130.v896959.v574918.v034202)) ≤ finrank ℚ F * w439130.v896959.w168457
        R.w793836 :=
      w580970 _
    have h2 : w439130.v896959.w168457 R.w793836 ≤ w439130.v896959.w168457 (∏ j, R.w026888 j ^ (ex r j - 1)) +
        w439130.v896959.w168457 (∏ j, R.ub j ^ (ex r j - 1)) + w439130.v896959.w168457 (∏ j, R.w916319 j ^ (ex r j - 1)) := by
      rw [w703012.w793836]
      linarith [w137327 ((∏ j, R.w026888 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.w916319 j ^ (ex r j - 1)), w137327 (∏ j, R.w026888 j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have w129223 := hR.w537118.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have w889255 := hR.w582664.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have w153652 := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : w439130.v896959.w168457 R.w793836 ≤ 10 * w351061.ht X := by
      linarith [hR.w925231, hR.w128421, hR.w910061]
    calc _ ≤ finrank ℚ F * w439130.v896959.w168457 R.w793836 := h1
      _ ≤ finrank ℚ F * (10 * w351061.ht X) := by gcongr
      _ = _ := by ring

end w403962.w525494
