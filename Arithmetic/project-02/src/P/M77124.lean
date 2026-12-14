import P.M83255
import P.M11848

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959
open w357961.w560388.w574028 (ex)

theorem w746867 (x : ℤ) : ∀ n : ℕ, v023688 (x ^ n) ≤ n * v023688 x
  | 0 => by simp [v023688]
  | n + 1 => by
    rw [pow_succ]
    have h1 := w291279 (x ^ n) x
    have h2 := w746867 x n
    push_cast
    linarith

theorem w963325 (n : ℤ) (hn : n ≠ 0) : v023688 n = Real.log |(n : ℝ)| := by
  unfold v023688
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem w534366 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem w822300 : w420866 := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, w910061, w925231, w128421, w107713, gcd, w570589, ⟨w094169, w620404, w186557⟩, ⟨w668707, w414222, w776493⟩, ⟨w396678, w892879, w378126⟩,
    ⟨w983234, w658210, w852863⟩, ⟨w197433, w617506, w472242⟩, w859674, w163472⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, w718680, w646646⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, w168457 (x * y) ≤ w168457 x + w168457 y := fun x y => (hL F x y).1
  have w869040 : ∀ x y : 𝓞 F, w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 := fun x y => (hL F x y).2.1
  have w369816 : ∀ x : 𝓞 F, w168457 (-x) = w168457 x := fun x => (hL F x 0).2.2.1
  have w507682 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => (hL F x 0).2.2.2.1
  have w276048 : ∀ x y : 𝓞 F, y ≠ 0 → w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have w859868 : ∀ x : 𝓞 F, x ≠ 0 → w370835 x ≤ (finrank ℚ F : ℝ) * w168457 x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, w168457 (n : 𝓞 F) = v023688 n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, w168457 (x - y) ≤ max (w168457 x) (w168457 y) + 1 := fun x y => by
    have := w869040 x (-y)
    rw [w369816 y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w831488 : 1 ≤ w627752 F := w421693 F
  have w367731 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((w859182 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold w859182; push_cast; ring
  have hcF : ((w288696 (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((w859182 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold w288696; push_cast; ring
  set L : ℝ := w627752 F with w257914
  set H : ℝ := w351061.ht X with w803135
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((w859182 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have w579870 : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have w262360 : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have w347094 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have w807921 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left w347094 hr0
      _ = r ^ 4 := by ring
  have w300143 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have w999239 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have w400209 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (w859182 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have w898270 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg w579870 w300143
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right w807921 w579870
  have tof : ∀ c : ℝ, c ≤ (w859182 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc w262360
  have w951282 : 1 * L ≤ T := tof 1 (by linarith)
  have w578538 : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have w380324 : (r : ℝ) * L ≤ T := tof r (by linarith)
  have w104413 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have w197979 : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have w058601 : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have w878509 : (w859182 (finrank ℚ F) : ℝ) * L ≤ T := tof (w859182 (finrank ℚ F) : ℝ) (by linarith)
  have w718289 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right w579870 w831488
  have t1 : 1 ≤ T := by linarith
  have w682183 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have w744651 : 0 ≤ T := by linarith
  have w715732 : 100 * T ≤ H := by
    have : 100 * T = ((w288696 (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have w308904 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) w579870
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have w702439 : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have w306108 : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left w744651 hd
  have w110546 : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have w907809 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg w579870 H0
  have w523529 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg w579870 w744651
  have hla : w168457 R.a ≤ H + 6 * T := by linarith
  have hlc : w168457 R.c ≤ H + 6 * T := by linarith
  have hlb : w168457 (R.c - R.a) ≤ H + 6 * T := by linarith
  have w952483 : v023688 R.M₀ ≤ 2 * T := by rw [w963325 _ w646646]; linarith
  have w012584 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → v023688 (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := w746867 s r
    rw [w963325 _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have w103335 : v023688 (R.w537118 ^ r) ≤ T := w012584 _ hsa w983234
  have w549602 : v023688 (R.w582664 ^ r) ≤ T := w012584 _ w718680 w197433
  have w153357 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → v023688 s ≤ T := fun s hs h1 => by
    rw [w963325 _ hs]; linarith
  have w085164 : v023688 R.w173738 ≤ T := w153357 _ hna w094169
  have w051830 : v023688 R.nb ≤ T := w153357 _ hnb w668707
  have w070958 : v023688 R.w597550 ≤ T := w153357 _ hnc w396678
  have pm := w291279
  have w444924 : v023688 R.M₁ ≤ 5 * T := by
    unfold w842366.M₁
    have := pm (R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb) R.w597550
    have := pm (R.w537118 ^ r * R.w582664 ^ r * R.w173738) R.nb
    have := pm (R.w537118 ^ r * R.w582664 ^ r) R.w173738
    have := pm (R.w537118 ^ r) (R.w582664 ^ r)
    linarith
  have w612032 : v023688 R.μ ≤ 7 * T := by
    unfold w842366.μ; have := pm R.M₀ R.M₁; linarith
  have w684624 : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have w986238 : (R.w173738 : 𝓞 F) * R.a = R.U * R.a₂ := R.w986238
  have w779527 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.w779527
  have w382967 : (R.w597550 : 𝓞 F) * R.c = R.W * R.c₂ := R.w382967
  have w717726 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.w717726
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (w684624 _ hna) ha (by rw [w986238, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (w684624 _ hnb) hb (by rw [w779527, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (w684624 _ hnc) hc0 (by rw [w382967, h0, zero_mul])
  have w013148 : w168457 R.U ≤ H + 7 * T := by
    have : w168457 R.U ≤ w168457 R.a + (r : ℝ) ^ 4 * L := w620404 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have w224538 : w168457 R.V ≤ H + 7 * T := by
    have : w168457 R.V ≤ w168457 (R.c - R.a) + (r : ℝ) ^ 4 * L := w414222 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have w271016 : w168457 R.W ≤ H + 7 * T := by
    have : w168457 R.W ≤ w168457 R.c + (r : ℝ) ^ 4 * L := w892879 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have w346681 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → w168457 (∏ j, u j ^ k j) ≤ w168457 y + (r : ℝ) ^ 4 * L) →
      w168457 y ≤ H + 6 * T → w168457 (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have w573261 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → w168457 (∏ j, u j ^ k j) ≤ w168457 y + (r : ℝ) ^ 4 * L) →
      w168457 y ≤ H + 6 * T → ∀ j, w168457 (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact w534366 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have w624206 : w168457 (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : w370835 R.a / (finrank ℚ F : ℝ) ≤ w168457 R.a := by
      rw [div_le_iff₀ (by linarith)]; have := w859868 R.a ha; linarith
    linarith
  have w712696 : w168457 ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : w370835 (R.c - R.a) / (finrank ℚ F : ℝ) ≤ w168457 (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := w859868 _ hb; linarith
    linarith
  have w107959 : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) w367731
    linarith
  have w655661 : w168457 (w153449 R v574918.v599770) ≤ H / r + 4 * T := by
    show w168457 R.α ≤ _
    have h1 : w168457 R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := w107959 (6 * T) (by linarith)
    linarith
  have w484241 : w168457 (w153449 R v574918.v641011) ≤ H / r + 4 * T := by
    show w168457 R.β ≤ _
    have h1 : w168457 (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := w107959 (6 * T) (by linarith)
    linarith
  have w415658 : w168457 (w153449 R v574918.v604374) ≤ H + 18 * T := by
    have e : w153449 R v574918.v604374 = ((R.μ * (R.w582664 ^ r * R.nb * R.w597550 * R.w173738) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold w842366.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.w582664 : 𝓞 F) ^ r * R.nb * R.w597550)) * w986238
    rw [e]
    have h1 := lmul ((R.μ * (R.w582664 ^ r * R.nb * R.w597550 * R.w173738) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.w582664 ^ r * R.nb * R.w597550 * R.w173738)
    have := pm (R.w582664 ^ r * R.nb * R.w597550) R.w173738
    have := pm (R.w582664 ^ r * R.nb) R.w597550
    have := pm (R.w582664 ^ r) R.nb
    linarith
  have w202496 : w168457 (w153449 R v574918.w277002) ≤ H + 18 * T := by
    have e : w153449 R v574918.w277002 = ((R.μ * (R.w537118 ^ r * R.w173738 * R.w597550 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold w842366.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.w537118 : 𝓞 F) ^ r * R.w173738 * R.w597550)) * w779527
    rw [e]
    have h1 := lmul ((R.μ * (R.w537118 ^ r * R.w173738 * R.w597550 * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.w537118 ^ r * R.w173738 * R.w597550 * R.nb)
    have := pm (R.w537118 ^ r * R.w173738 * R.w597550) R.nb
    have := pm (R.w537118 ^ r * R.w173738) R.w597550
    have := pm (R.w537118 ^ r) R.w173738
    linarith
  have w664700 : ∀ y : 𝓞 F, w168457 y ≤ H + 6 * T → w168457 ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have w053395 : w168457 (w153449 R v574918.a) ≤ H + 18 * T := w664700 _ hla
  have w635617 : w168457 (w153449 R v574918.b) ≤ H + 18 * T := w664700 _ hlb
  have w013515 : w168457 (w153449 R v574918.c) ≤ H + 18 * T := w664700 _ hlc
  have lm : w168457 (w153449 R v574918.m) ≤ 14 * T := by
    show w168457 ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have w060591 : w168457 (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.w173738 : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * w986238
    have h1 := w276048 (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.w173738 : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left w013148 w110546
    linarith
  have w265444 : w168457 (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * w779527
    have h1 := w276048 (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left w224538 w110546
    linarith
  have w342259 : w168457 R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.w597550 : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * w382967
    have h1 := w276048 R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.w597550 : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left w271016 w110546
    linarith
  have w022702 : w168457 R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.w582664 ^ r * R.nb * R.w597550 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold w842366.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.w582664 ^ r * R.nb * R.w597550 : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.w582664 ^ r * R.nb) R.w597550
    have := pm (R.w582664 ^ r) R.nb
    linarith
  have lb1 : w168457 R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.w537118 ^ r * R.w173738 * R.w597550 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold w842366.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.w537118 ^ r * R.w173738 * R.w597550 : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.w537118 ^ r * R.w173738) R.w597550
    have := pm (R.w537118 ^ r) R.w173738
    linarith
  have w428410 : w168457 R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold w842366.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.w537118 ^ r * R.w582664 ^ r * R.w173738 * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.w537118 ^ r * R.w582664 ^ r * R.w173738) R.nb
    have := pm (R.w537118 ^ r * R.w582664 ^ r) R.w173738
    have := pm (R.w537118 ^ r) (R.w582664 ^ r)
    linarith
  have w406971 : w168457 R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc w579870
    linarith only [w163472, h1, w878509, w306108]
  have w978236 : w168457 R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination w717726
    have h1 := w276048 R.t₀ R.c hc0
    rw [e] at h1
    have h2 := w869040 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, w369816] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (v023688 R.M₀) (w168457 (R.s₀ * R.a)) ≤ v023688 R.M₀ + w168457 (R.s₀ * R.a) :=
      max_le (by linarith [w507682 (R.s₀ * R.a)]) (by linarith [w796135 R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc w110546
    linarith
  have w566256 : w168457 (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := w869040 R.s₀ R.t₀
    have h2 : max (w168457 R.s₀) (w168457 R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) w978236
    linarith
  have w571681 : w168457 (w153449 R v574918.v034202) ≤ 3 * H + 21 * T := by
    show w168457 R.φ ≤ _
    unfold w842366.φ
    have h1 := w346681 R.w026888 R.a w620404 hla
    have h2 := w346681 R.ub (R.c - R.a) w414222 hlb
    have h3 := w346681 R.w916319 R.c w892879 hlc
    have := lmul ((∏ j, R.w026888 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.w916319 j ^ (ex r j - 1))
    have := lmul (∏ j, R.w026888 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have w178838 : w168457 (w153449 R (v574918.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show w168457 (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have w997900 : w168457 (w153449 R (v574918.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show w168457 ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have w981658 : w168457 (w153449 R (v574918.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show w168457 (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (w168457 (R.t₀ * R.b₁ * R.a₁)) (w168457 ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have w517794 := w573261 R.w026888 R.a w620404 hla
  have lub := w573261 R.ub (R.c - R.a) w414222 hlb
  have w630276 := w573261 R.w916319 R.c w892879 hlc
  have w091241 : H / r ≤ H := div_le_self H0 (by linarith)
  have w201815 : ((w288696 (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans w655661 (by linarith)
      · exact le_trans w484241 (by linarith)
      · exact le_trans w415658 (by linarith)
      · exact le_trans w202496 (by linarith)
      · exact le_trans w053395 (by linarith)
      · exact le_trans w635617 (by linarith)
      · exact le_trans w013515 (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (w978236 : w168457 (w153449 R v574918.s) ≤ _) (by linarith)
      · exact le_trans (w566256 : w168457 (w153449 R v574918.t) ≤ _) (by linarith)
      · exact le_trans w571681 (by linarith)
    · fin_cases i
      · exact le_trans w178838 (by linarith)
      · exact le_trans w997900 (by linarith)
      · exact le_trans w981658 (by linarith)
    · fin_cases v
      · exact le_trans (w517794 j : w168457 (w153449 R (v574918.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : w168457 (w153449 R (v574918.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (w630276 j : w168457 (w153449 R (v574918.u 2 j)) ≤ _) (by linarith)
  · rw [w201815]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [w201815]; linarith
  · rw [w201815]; linarith
  · rw [w201815]; linarith

end w439130.F
