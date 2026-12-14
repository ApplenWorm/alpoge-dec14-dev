import P.M05058
import P.M94612

section

noncomputable section
namespace w403962.w965034
open w439130 w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

namespace Liouville

theorem w469918 (u v : ℤ) : w439130.v023688 (u * v) ≤ w439130.v023688 u + w439130.v023688 v := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem w269138 {c : ℤ} (h : c ≠ 0) : w439130.v023688 c = Real.log |(c : ℝ)| := by
  unfold w439130.v023688
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem w805544 {c : ℤ} (h : |c| ≤ 1) : w439130.v023688 c = 0 := by
  unfold w439130.v023688
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem w406082 {c : ℤ} {R : ℝ} (h1 : 1 ≤ R)
    (h : |(c : ℝ)| ≤ R) : w439130.v023688 c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem w322328 {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    w439130.v023688 c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact w406082 (one_le_pow₀ hX) h

theorem w450468 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ w859874 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem w180868 (Φ : MvPolynomial (Fin 2) ℤ)
    (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ w859874 Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact w450468 Φ

theorem w695118 (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ w859874 Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact w180868 Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact w450468 Φ

theorem w861022 (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem w131919 (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ w859874 Φ) (d : Fin 3 →₀ ℕ)
    (j : Unit) :
    |((w192940 Φ j).coeff d : ℝ)| ≤ w859874 Φ := by
  simp only [w192940, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [w861022, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact w695118 Φ d

theorem w611992 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem w787516 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := w611992 h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem w065011 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) :
        (w192940 Φ j).totalDegree ≤ δ := by
  unfold w192940
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (w787516 ha hb h)

theorem w664334 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : w206100 Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ w206100 Φ 0 y := by
  have he : w206100 Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [w206100, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have w579870 : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at w713276
    exact w713276 rfl
  have hw := w611992 h (MvPolynomial.mem_support_iff.1 hd)
  rw [w579870, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := w611992 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem w550688 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : w206100 Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ w206100 Φ x 0 := by
  have he : w206100 Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [w206100, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have w110546 : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at w713276
    exact w713276 rfl
  have hw := w611992 h (MvPolynomial.mem_support_iff.1 hd)
  rw [w110546, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := w611992 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem w165400 (a b : ℕ) (x y : ℤ) : 0 ≤ w136728 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem w231487 {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ w136728 a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ w136728 a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem w350084 (a : ℕ) {b : ℕ} (hb : 0 < b)
    (x y : ℤ) : |(y : ℝ)| ≤ w136728 a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ w136728 a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem w584942 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : w206100 Φ 0 y ≠ 0) :
    w136728 a b 0 y ^ (δ : ℝ) ≤ |(w206100 Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := w664334 hb h y hm
  have hX : w136728 a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold w136728
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |w206100 Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have w354342 : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), w354342, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|w206100 Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem w687377 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : w206100 Φ x 0 ≠ 0) :
    w136728 a b x 0 ^ (δ : ℝ) ≤ |(w206100 Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := w550688 ha h x hm
  have hX : w136728 a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold w136728
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |w206100 Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have w354342 : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), w354342, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|w206100 Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem w517891 {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (w619423 : a + b < δ)
    (w424746 : δ ≤ k) (w284538 : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (w959597 : (δ : ℝ) * μ ≤ a * K + e)
    (w328243 : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (w417255 a b δ + β))
    (hN : w054939 a b δ k K e μ) (hC : v285448 (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : v999155 a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : w206100 Φ x y ≠ 0) (w831488 : 1 ≤ w859874 Φ) (w632629 : (J₀ : ℝ) + 1 ≤ Real.log (w136728 a b x y))
    (hQ : (Q : ℝ) * Real.log (w859874 Φ) ≤ Real.log (w136728 a b x y))
    (w898405 : 1 + Real.log (w859874 Φ) ≤ Real.log (w136728 a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (w573381 : |((![x, y] i : ℤ) : ℝ)| = w136728 a b x y ^ (wt a b i))
    (w290392 : |(w206100 Φ x y : ℝ)| ≤ w136728 a b x y ^ ((δ : ℝ) - w417255 a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, w660390⟩ : ∃ X, X = w136728 a b x y := ⟨_, rfl⟩
  have w912682 : |(x : ℝ)| ≤ X ^ a := w660390 ▸ w231487 b ha x y
  have w793224 : |(y : ℝ)| ≤ X ^ b := w660390 ▸ w350084 a hb x y
  have w966046 : 0 ≤ X := w660390 ▸ w165400 a b x y
  rw [← w660390] at w632629 hQ w898405 w573381 w290392
  obtain ⟨w688841, w038167⟩ : ∃ w688841, w688841 = Real.log X := ⟨_, rfl⟩
  rw [← w038167] at w632629 hQ w898405
  have w924275 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have w235471 : 1 ≤ w688841 := by linarith
  have w023941 : 0 ≤ w688841 := by linarith
  have w437185 : 0 < X := by
    rcases w966046.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at w038167
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos w437185.le hc.le
    linarith
  have w244542 : 0 ≤ Real.log (w859874 Φ) := Real.log_nonneg w831488
  have w405225 : w439130.v023688 x ≤ a * w688841 := w038167 ▸ w322328 hX1 w912682
  have w926924 : w439130.v023688 y ≤ b * w688841 := w038167 ▸ w322328 hX1 w793224
  have w155656 : 0 < |(w206100 Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have w528198 : 0 ≤ w417255 a b δ := Real.sqrt_nonneg _
  have w708879 : |(w206100 Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact w290392.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have w467818 : w439130.v023688 (w206100 Φ x y) ≤ δ * w688841 := w038167 ▸ w322328 hX1 w708879
  have w496657 : w439130.v023688 (w206100 Φ x y) ≤ ((δ : ℝ) - w417255 a b δ - β) * w688841 := by
    rw [w269138 hm, w038167, ← Real.log_rpow w437185]
    exact Real.log_le_log w155656 w290392
  obtain ⟨B, w259668⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← w259668] at w328243
  have w342519 : (δ : ℝ) ≤ B := by rw [w259668]; exact_mod_cast le_max_left δ b
  have w287275 : (b : ℝ) ≤ B := by rw [w259668]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have w174466 : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, w485398⟩ : ∃ J : ℝ, J = 4 * B * w688841 := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have w281186 : 0 < J := by rw [w485398]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have w173942 : J ≠ 0 := w281186.ne'
  have w352718 : 3 * w688841 ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) w023941
    rw [w485398]
    linarith
  obtain ⟨s, w361782⟩ : ∃ s : ℝ, s = w688841 / J := ⟨_, rfl⟩
  obtain ⟨τ, w060693⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => w439130.v023688 (w041377 Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, w675145⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have w340300 : s * J = w688841 := by rw [w361782, div_mul_cancel₀ _ w173942]
  have w845335 : ∀ l, τ l * J = w439130.v023688 (w041377 Φ x y l) := fun l => by rw [w060693, div_mul_cancel₀ _ w173942]
  have w333658 : w041377 Φ x y 0 = x := rfl
  have w922698 : w041377 Φ x y 1 = y := rfl
  have hz2 : w041377 Φ x y 2 = w206100 Φ x y := rfl
  have hzb : ∀ l, w439130.v023688 (w041377 Φ x y l) ≤ B * w688841 := by
    intro l
    fin_cases l
    · exact w405225.trans (mul_le_mul_of_nonneg_right (hab'.trans w287275) w023941)
    · exact w926924.trans (mul_le_mul_of_nonneg_right w287275 w023941)
    · exact w467818.trans (mul_le_mul_of_nonneg_right w342519 w023941)
  have w551961 : ∀ l, 0 ≤ τ l := fun l => by
    rw [w060693]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) w281186.le
  obtain ⟨D, hD0, w785565, w393929⟩ := hN Φ hΦ
  have w961853 : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, w346909⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne w961853 with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : w041377 Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have w000881 : ∀ j f, eval (w041377 Φ x y) (w656764 i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [w656764, eval_mul, eval_C, eval_X]
    rw [hzi, w346909]
  have w174869 : w439130.v023688 |(![x, y] i : ℤ)| = (wt a b i : ℝ) * w688841 := by
    rw [w269138 (abs_ne_zero.2 w961853), Int.cast_abs, abs_abs, w573381, Real.log_pow, w038167]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans w287275
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have w528902 : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [w361782]; exact div_nonneg w023941 w281186.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (w551961 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
            (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [w675145, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w753540 : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * w688841 / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = w688841 * ((wt a b i : ℝ) * K + e) -
        (w688841 * δ - w439130.v023688 (w206100 Φ x y)) * μ + J / k := by
      have h := w845335 2
      rw [hz2] at h
      rw [w675145, ← w340300, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * w688841 / J)) * J = K * (wt a b i : ℝ) * w688841 := by
      rw [mul_assoc, div_mul_cancel₀ _ w173942]
      ring
    have g1 : w688841 * (e + 4 * B / k) ≤ w688841 *
        (μ * (w417255 a b δ + β)) := mul_le_mul_of_nonneg_left w328243 w023941
    have g2 : w439130.v023688 (w206100 Φ x y) * μ ≤
        ((δ : ℝ) - w417255 a b δ - β) * w688841 * μ := mul_le_mul_of_nonneg_right w496657 hμ.le
    have w506181 : J / k = w688841 * (4 * B / k) := by rw [w485398]; ring
    refine le_of_mul_le_mul_right ?_ w281186
    rw [e1, e2, w506181]
    linarith
  have w646646 : x * y * w206100 Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have w138088 : w439130.v023688 (x * y * w206100 Φ x y * D) ≤ k * J := by
    have h1 := w469918 (x * y * w206100 Φ x y) D
    have h2 := w469918 (x * y) (w206100 Φ x y)
    have h3 := w469918 x y
    have h4 : (k : ℝ) * (1 + Real.log (w859874 Φ)) ≤ k * w688841 := mul_le_mul_of_nonneg_left w898405 w532320.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have w911673 : ((a : ℝ) + b + δ) * w688841 ≤ 2 * k * w688841 := mul_le_mul_of_nonneg_right h5 w023941
    have h7 : (k : ℝ) * (3 * w688841) ≤ k * J := mul_le_mul_of_nonneg_left w352718 w532320.le
    linarith
  obtain ⟨p, hp, w729626, hkp, hF⟩ := hC J (w041377 Φ x y) (w192940 Φ) (w656764 i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * w206100 Φ x y * D) (by linarith)
    (fun l => ⟨(w845335 l).ge, by
      rw [w060693]
      rw [div_le_iff₀ w281186]
      have := hzb l
      rw [w485398]
      linarith⟩)
    (fun j => ⟨⟨(w065011 ha hb (by omega) hΦ.iso j).trans w424746, fun d => by
      have h1 := w406082 w831488 (w131919 Φ w831488 d j)
      have h2 : (Q : ℝ) * w439130.v023688 ((w192940 Φ j).coeff d) ≤ Q * Real.log (w859874 Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [w192940, map_sub, eval_X, eval_rename]
      have w100591 : (w041377 Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [w100591]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [w656764]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(w656764 i σ j f).coeff d| ≤ 1 := by
          simp only [w656764, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [w805544 h, mul_zero]
        exact w281186.le⟩, w284538, by
        rw [w000881]
        exact abs_pos.2 w961853, by
        rw [w000881, w174869, w485398]
        have := mul_le_mul_of_nonneg_right hwB w023941
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, w528902, by
        rw [Fintype.sum_unique, w000881, w174869]
        exact w753540⟩)
    w646646 w138088
  have hs0 : 0 ≤ s := by rw [w361782]; exact div_nonneg w023941 w281186.le
  have w239805 : ∀ l, ∀ c : ℕ, w439130.v023688 (w041377 Φ x y l) ≤ c * w688841 → τ l ≤ c * s := fun l c h => by
    rw [w060693, w361782, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right w281186).2 h
  obtain ⟨F, w115941, w933724⟩ := w393929 i σ x y hσ hx hy hm p hp hkp w729626 s τ hs0 (w551961 0) (w239805 0 a w405225)
      (w551961 1)
    (w239805 1 b w926924) (w551961 2) (w239805 2 δ w467818)
  rw [← w675145] at w115941
  exact w933724 (hF F w115941)

end Liouville

open Liouville in
theorem w955009 : w829290 := by
  intro a b δ n k K J₀ Q e μ ha hab w619423 hG hN hC Φ hΦ x y hm hX
  obtain ⟨w809222, w424746, w284538, hμ, w959597, w328243⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have w120671 : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [w206100])
  have w831488 : 1 ≤ w859874 Φ := w981920 w120671
  have w244542 : 0 ≤ Real.log (w859874 Φ) := Real.log_nonneg w831488
  have w307765 : (0 : ℝ) ≤ Q * Real.log (w859874 Φ) := mul_nonneg (Nat.cast_nonneg _) w244542
  have w402968 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have w632629 : (J₀ : ℝ) + 1 ≤ Real.log (w136728 a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (w859874 Φ) ≤ Real.log (w136728 a b x y) := by linarith
  have w898405 : 1 + Real.log (w859874 Φ) ≤ Real.log (w136728 a b x y) := by linarith
  have w764872 : 1 ≤ Real.log (w136728 a b x y) := by linarith
  have w437185 : 0 < w136728 a b x y := by
    rcases (w165400 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at w764872
      linarith
  have hX1 : 1 < w136728 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos w437185.le hc
    linarith
  have w528198 : 0 ≤ w417255 a b δ := Real.sqrt_nonneg _
  have hlt : w136728 a b x y ^ ((δ : ℝ) - w417255 a b δ - 1 / ((n : ℝ) + 1)) < w136728 a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (w584942 ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (w687377 ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have w495200 : w136728 a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine w517891 ha hab w619423 w424746 w284538 hμ hβ w959597 w328243 hN hC hΦ hx0 hy0 hm w831488 w632629 hQ
        w898405 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = w136728 a b x y ^ a
    rw [w495200, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have w178158 : w136728 a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine w517891 ha hab w619423 w424746 w284538 hμ hβ w959597 w328243 hN hC hΦ hx0 hy0 hm w831488 w632629 hQ
        w898405 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = w136728 a b x y ^ b
    rw [w178158, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end w403962.w965034
