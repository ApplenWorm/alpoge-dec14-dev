module
public import P.M00949

@[expose] public section

noncomputable section
namespace w439130.w859866.w451509
open Polynomial

private lemma w165779 {s : Finset ℕ} {Z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hs : s.card ≤ Z)
    (w862527 : ∀ d ∈ s, d ≤ Z) : ∑ d ∈ s, (d : ℝ) ^ ε ≤ (Z : ℝ) ^ (1 + ε) := by
  calc ∑ d ∈ s, (d : ℝ) ^ ε ≤ s.card • (Z : ℝ) ^ ε :=
        Finset.sum_le_card_nsmul _ _ _ fun d hd =>
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast w862527 d hd) hε
    _ ≤ (Z : ℝ) * (Z : ℝ) ^ ε := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = (Z : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add' (Nat.cast_nonneg _) (by linarith), Real.rpow_one]

private lemma w608521 {X : ℝ} (hX : 1 ≤ X) {z : ℝ} (hz : z ≤ 0) :
    (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ 2 ^ (-z) * X ^ (z / 4) := by
  have w857782 : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have w722820 : (1 : ℝ) ≤ ⌊X ^ (1 / 4 : ℝ)⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using w857782)
  have hlt := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))
  calc (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ (X ^ (1 / 4 : ℝ) / 2) ^ z :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hz
    _ = 2 ^ (-z) * X ^ (z / 4) := by
        rw [Real.div_rpow (by linarith) (by norm_num), ← Real.rpow_mul (by linarith),
          Real.rpow_neg (by norm_num), show 1 / 4 * z = z / 4 by ring, div_eq_mul_inv, mul_comm]

private lemma w595884 {X a b : ℝ} (hX : 1 ≤ X) (h : 1 + a ≤ b) : X * X ^ a ≤ X ^ b := by
  calc X * X ^ a = X ^ (1 + a) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX h

theorem w644521 : ∀ (hT : w152898) (hL : w708700) (hS : w804859)
    (hP : w417253) (hK : w458506) (hV : w887859) (hD : w690777)
    (hW : w652990), w558093 := by
  intro hT hL hS hP hR hV hD hW f H k N Cb hf hr hH hk hN w373821 X
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (N : ℝ) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 100 := ⟨_, rfl⟩
  have w393059 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have w458178 : 0 < η := by rw [hη]; positivity
  have w387727 : η ≤ 1 / 8 := by rw [hη]; exact one_div_le_one_div_of_le (by norm_num) w393059
  have hε0 : 0 < ε := by rw [hε]; norm_num
  have w058858 : 1 / ((100 : ℕ) : ℝ) = ε := by rw [hε]; norm_num
  obtain ⟨K, w423438⟩ : ∃ K : ℝ, K = ((w405118 f.natDegree H k * w843416 f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, w505367⟩ : ∃ K₂ : ℝ, K₂ = ((w405118 f.natDegree H 2 * w843416 f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨A, w948971⟩ : ∃ A : ℝ, A = (w008147 f.natDegree H N : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := w423438 ▸ Nat.cast_nonneg _
  have w631564 : 0 ≤ K₂ := w505367 ▸ Nat.cast_nonneg _
  have w671926 : 0 ≤ A := w948971 ▸ Nat.cast_nonneg _
  have hK : ∀ d : ℕ, Squarefree d → (w576438 f (d ^ k) : ℝ) ≤ K * (d : ℝ) ^ ε := by
    rw [w423438, hε]
    exact hR f H k hf hr hH (by omega)
  have hK₂ : ∀ d : ℕ, Squarefree d → (w576438 f (d ^ 2) : ℝ) ≤ K₂ * (d : ℝ) ^ ε := by
    rw [w505367, hε]
    exact hR f H 2 hf hr hH (by norm_num)
  have hC' : ∀ Y : ℕ, 1 ≤ Y → |w651094 f k - ∑ d ∈ Finset.Icc 1 Y,
      (ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k| ≤ 2 * K * (Y : ℝ) ^ (1 + ε - k) := by
    rw [w423438, ← w058858]
    exact hD f k _ 100 hk (by norm_num) fun d hd => by rw [w058858, ← w423438]; exact hK d hd
  have w524708 : ∀ Y Z : ℕ, 1 ≤ Y →
      ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-(2 - ε)) ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := by
    simpa only [Nat.cast_ofNat] using hW 2 (2 - ε) (by norm_num) (by rw [hε]; norm_num)
  have hA : ∀ m : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤ A * (X : ℝ) ^ (η / 4) := by
    intro m hm w290392 h0
    rw [w948971, show η / 4 = 1 / (4 * (N : ℝ)) by rw [hη]; ring]
    exact hV f H N hr (by omega) hH m X hm w290392 h0
  have hCB : ∀ X : ℕ, (w233150 f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - η) := by
    rw [hη]
    exact w373821
  have w354342 : (1 : ℝ) - 1 / ((2 * N : ℕ) : ℝ) = 1 - η / 2 := by
    rw [hη]
    push_cast
    ring
  rw [w354342]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ (-(ε - 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have w009678 : c ≤ 2 := by
    rw [hc]
    calc (2 : ℝ) ^ (-(ε - 1)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hε]; norm_num)
      _ = 2 := Real.rpow_one 2
  obtain ⟨w809109, w916902⟩ : ∃ w809109 : ℝ, w809109 = (Cb : ℝ) + K₂ * 2 * c + K₂ := ⟨_, rfl⟩
  have w446516 : (f.natDegree : ℝ) + A * w809109 + K + 2 * K * c ≤ (w839403 f.natDegree H k N Cb : ℝ) := by
    have e : (w839403 f.natDegree H k N Cb : ℝ) = f.natDegree + A * (Cb + 5 * K₂) + 5 * K := by
      rw [w948971, w423438, w505367]
      unfold w839403
      push_cast
      ring
    have h1 : A * w809109 ≤ A * (Cb + 5 * K₂) := mul_le_mul_of_nonneg_left (by rw [w916902]; nlinarith) w671926
    rw [e]
    nlinarith
  clear w423438 w505367 w948971 hR hV hD hW w373821
  have hXe : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w446516 hXe)
  clear w446516
  rcases Nat.eq_zero_or_pos X with rfl | hX1
  · have h0 : (0 : ℝ) ^ (1 - η / 2) = 0 := Real.zero_rpow (by linarith)
    simp [w341782, h0]
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hr
  have w053627 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have w974735 : ∀ a b : ℝ, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  set Y : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have w108896 : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have w722820 : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have w116192 : (1 : ℝ) ≤ Y := by exact_mod_cast w722820
  have w293285 : (Y : ℝ) ^ (ε - 1) ≤ c * (X : ℝ) ^ ((ε - 1) / 4) := by
    rw [hc]
    exact w608521 hx1 (by linarith)
  have w853981 : (Y : ℝ) ^ (1 + ε) ≤ (X : ℝ) ^ (1 / 4 * (1 + ε)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) w108896 (by linarith)
  set S₁ := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w838816 f (d ^ k) X
  set P := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k
  have hsplit : |(w341782 f k X : ℝ) - w651094 f k * X| ≤
      |(w341782 f k X : ℝ) - S₁| + |S₁ - X * P| + X * |w651094 f k - P| := by
    have e : (w341782 f k X : ℝ) - w651094 f k * X =
        ((w341782 f k X : ℝ) - S₁) + (S₁ - X * P) + (X : ℝ) * (P - w651094 f k) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X), abs_sub_comm P]
  have h1 := hT f k Y X (by omega) w029106
  have h2 := hS f k Y X (by omega)
  have h3 := hC' Y w722820
  have h4 := hL f k Y X hk w722820
  have w579418 : (Y : ℝ) * f.natDegree ≤ f.natDegree * (X : ℝ) ^ (1 - η / 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (w108896.trans (w974735 _ _ (by linarith))) (Nat.cast_nonneg _)
  have w035530 : ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (w576438 f (d ^ k) : ℝ) ≤ K * (X : ℝ) ^ (1 - η / 2) := by
    calc ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (w576438 f (d ^ k) : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 Y with Squarefree d, K * (d : ℝ) ^ ε :=
          Finset.sum_le_sum fun d hd => hK d (Finset.mem_filter.mp hd).2
      _ = K * ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (d : ℝ) ^ ε := by rw [Finset.mul_sum]
      _ ≤ K * (Y : ℝ) ^ (1 + ε) := by
          refine mul_le_mul_of_nonneg_left (w165779 hε0.le ?_ fun d hd => ?_) hK0
          · exact (Finset.card_filter_le _ _).trans (by simp)
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      _ ≤ K * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (w853981.trans (w974735 _ _ (by linarith))) hK0
  have htail : (X : ℝ) * |w651094 f k - P| ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) := by
    have w245841 : (Y : ℝ) ^ (1 + ε - k) ≤ (Y : ℝ) ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le w116192 (by linarith)
    calc (X : ℝ) * |w651094 f k - P| ≤ X * (2 * K * (c * (X : ℝ) ^ ((ε - 1) / 4))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hx0.le
          exact mul_le_mul_of_nonneg_left (w245841.trans w293285) (by positivity)
      _ = 2 * K * c * (X * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (w595884 hx1 (by linarith)) (by positivity)
  have w157548 : ∀ e ∈ {e ∈ Finset.Ioc Y (Y * Nat.sqrt X) | Squarefree e},
      (w838816 f (e ^ 2) X : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) + K₂ * (e : ℝ) ^ ε := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Ioc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hρ := hK₂ e he.2
    have hpc := (abs_le.mp (hP f (e ^ 2) X (Nat.one_le_pow _ _ (by omega)))).2
    have hq : (X : ℝ) * w576438 f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
      calc (X : ℝ) * w576438 f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * (K₂ * (e : ℝ) ^ ε) / ((e ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = X * K₂ * ((e : ℝ) ^ ε / (e : ℝ) ^ 2) := by push_cast; ring
        _ = X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
            rw [show -(2 - ε) = ε - 2 by ring, Real.rpow_sub he0, Real.rpow_two]
    linarith
  have w931850 : ((Y * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_eq_rpow _).le
    calc ((Y * Nat.sqrt X : ℕ) : ℝ) = Y * (Nat.sqrt X : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul w108896 hs (by positivity) (by positivity)
      _ = (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have w203289 : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
    calc _ ≤ ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), (e : ℝ) ^ (-(2 - ε)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := w524708 Y _ w722820
      _ ≤ 2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
          rw [show 1 - (2 - ε) = ε - 1 by ring]
          exact mul_le_mul_of_nonneg_left w293285 (by norm_num)
  have w392273 : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      (X : ℝ) ^ (3 / 4 * (1 + ε)) := by
    refine (w165779 (Z := Y * Nat.sqrt X) hε0.le ?_ fun e he => ?_).trans ?_
    · exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2
    · rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (by positivity) w931850 (by linarith)
  have w361782 := Finset.sum_le_sum w157548
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at w361782
  have hb : (w233150 f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - 3 * η / 4) :=
    (hCB X).trans (mul_le_mul_of_nonneg_left (w974735 _ _ (by linarith)) (Nat.cast_nonneg _))
  have hA1 : (X : ℝ) * K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) := by
    calc _ ≤ (X : ℝ) * K₂ * (2 * (c * (X : ℝ) ^ ((ε - 1) / 4))) :=
          mul_le_mul_of_nonneg_left w203289 (by positivity)
      _ = K₂ * 2 * c * ((X : ℝ) * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) :=
          mul_le_mul_of_nonneg_left (w595884 hx1 (by linarith)) (by positivity)
  have hA2 : K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      K₂ * (X : ℝ) ^ (1 - 3 * η / 4) :=
    mul_le_mul_of_nonneg_left (w392273.trans (w974735 _ _ (by linarith))) w631564
  open scoped Classical in
  set s := {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
    ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} with hs
  have w110434 := (Nat.cast_le (α := ℝ)).mpr h4
  push_cast at w110434
  have hcard : (s.card : ℝ) ≤ w809109 * (X : ℝ) ^ (1 - 3 * η / 4) := by
    have e : w809109 * (X : ℝ) ^ (1 - 3 * η / 4) = Cb * (X : ℝ) ^ (1 - 3 * η / 4) +
        K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) + K₂ * (X : ℝ) ^ (1 - 3 * η / 4) := by rw [w916902]; ring
    linarith
  have w109900 : ∑ m ∈ s, (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
      A * w809109 * (X : ℝ) ^ (1 - η / 2) := by
    calc _ ≤ s.card • (A * (X : ℝ) ^ (η / 4)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
          rw [hs, Finset.mem_filter, Finset.mem_Icc] at hm
          exact hA m hm.1.1 hm.1.2 hm.2.1
      _ = s.card * (A * (X : ℝ) ^ (η / 4)) := nsmul_eq_mul _ _
      _ ≤ w809109 * (X : ℝ) ^ (1 - 3 * η / 4) * (A * (X : ℝ) ^ (η / 4)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * w809109 * (X : ℝ) ^ (1 - η / 2) := by
          rw [show (1 : ℝ) - η / 2 = (1 - 3 * η / 4) + η / 4 by ring, Real.rpow_add hx0]
          ring
  have e : ((f.natDegree : ℝ) + A * w809109 + K + 2 * K * c) * (X : ℝ) ^ (1 - η / 2) =
      f.natDegree * (X : ℝ) ^ (1 - η / 2) + A * w809109 * (X : ℝ) ^ (1 - η / 2) + K * (X : ℝ) ^ (1 - η / 2) +
        2 * K * c * (X : ℝ) ^ (1 - η / 2) := by ring
  linarith

end w439130.w859866.w451509
