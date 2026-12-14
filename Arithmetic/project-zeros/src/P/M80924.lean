module
public import P.M03475
public import P.M88318
public import P.M98304
public import P.M30789
public import P.M96223
public import P.M20950
public import P.M92027
public import P.M80253
public import P.M96708
public import P.M21508
public import P.M82979

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.w665743

open Classical

theorem w942170 (hH : w883580.w416668) (hT : w920300.v193216.w103517) : w920300.w665743.w932320 := by
  obtain ⟨w725714, hB⟩ := w920300.Base.w663268 hH hT
  obtain ⟨w601006, w438222, K, hK1, hW⟩ := w915280 hH
  refine ⟨max w725714 w601006, 1 / 500, by norm_num, ?_⟩
  intro ce hce C₁ C₂ cg hC₂
  obtain ⟨w333408, hW⟩ := hW ce (le_trans (le_max_right _ _) hce)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 8 * |C₁| + 28 := ⟨_, rfl⟩
  have w316364 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨w328809, w186227, hB⟩ := hB ce (le_trans (le_max_left _ _) hce) C₀ (1 / 20) w316364 (by norm_num) le_rfl
  obtain ⟨C, C', w084730, hC', hB⟩ := hB (C₂ + 4)
  have w819175 : 0 ≤ C := by linarith
  refine ⟨max 6 (K * (2 * C' + 1)), ?_⟩
  intro ϑ A w370961
  obtain ⟨Ab, w914168⟩ : ∃ Ab : ℝ, Ab = |A| + 8 * |C₁| + 28 := ⟨_, rfl⟩
  have w717871 : 28 ≤ Ab := by rw [w914168]; linarith [abs_nonneg A, abs_nonneg C₁]
  have w437131 : C₀ ≤ Ab := by rw [w914168, hC₀]; linarith [abs_nonneg A]
  obtain ⟨hb, w513270, hB⟩ := hB ϑ Ab w370961
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈2 * |C₁|⌉₊ + 3 := ⟨_, rfl⟩
  have hP1 : 2 * |C₁| + 3 ≤ (P : ℝ) := by
    rw [hP]; push_cast; linarith [Nat.le_ceil (2 * |C₁|)]
  have hP2 : (P : ℝ) ≤ 2 * |C₁| + 4 := by
    rw [hP]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * |C₁| by positivity)]
  have w169846 : 1 ≤ P := by omega
  obtain ⟨w793076, w848321⟩ : ∃ w793076 : ℕ, w793076 = max w438222 1 := ⟨_, rfl⟩
  have w213209 : 1 ≤ w793076 := by rw [w848321]; exact le_max_right _ _
  have w286893 : w438222 ≤ w793076 := by rw [w848321]; exact le_max_left _ _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = w328809 + 2 * |C₁| + 8 := ⟨_, rfl⟩
  refine ⟨max hb (max (w793076 * b₀) (2 * Ab)), lt_max_of_lt_left w513270, ?_⟩
  intro a
  obtain ⟨w083559, w010438, hB⟩ := hB a
  obtain ⟨b, w700477⟩ : ∃ b : ℝ, b = b₀ + |a| + |w083559| + 2 * w328809 + 6 := ⟨_, rfl⟩
  obtain ⟨cS, w234599⟩ : ∃ cS : ℕ, cS = w333408 + 3000000 + cg + 1 := ⟨_, rfl⟩
  refine ⟨1000 * b + 2 * w328809 + |w083559| + 2 * |C₁| + 20, max w010438 (cS * ⌈b⌉₊), ?_⟩
  intro B
  obtain ⟨w553505, hB⟩ := hB B
  obtain ⟨w335080, -, hS⟩ := w920300.v468098.w167928.w229516 w793076 cS ϑ (10 ^ 6 * (C + P + 2)) B w370961 w213209 (by omega)
  obtain ⟨w947616, hN⟩ := w851196.w382533 w370961 (max (max (10 ^ 4) (Real.exp 1)) (max C' (max C (4 * K))))
    (max (max (Real.exp 700) (10 ^ 5)) (10 * K))
  refine ⟨max w553505 (max w335080 w947616), ?_⟩
  intro x hx η w358774 w749976 n hn1 hn2
  have w254376 : w947616 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨w912682, w364623⟩ := hN x w254376
  have w501123 : (10 : ℝ) ^ 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w912682
  have w792233 : C' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) w912682
  have w660189 : C ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) w912682
  have hKx : 4 * K ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) w912682
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x))
  have w981415 : max (max (Real.exp 700) (10 ^ 5)) (10 * K) ≤ (n : ℝ) := w364623.trans hn1
  have w748074 : (10 : ℝ) ^ 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w981415
  have w941284 : 10 * K ≤ (n : ℝ) := le_trans (le_max_right _ _) w981415
  have w607361 : 700 ≤ Real.log n := by
    have h1 : Real.exp 700 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w981415
    have := Real.log_le_log (Real.exp_pos 700) h1
    rwa [Real.log_exp] at this
  have w419106 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have w258206 : 1 ≤ n := by omega
  have w282104 : (1 : ℝ) ≤ n := by exact_mod_cast w258206
  have w262360 : 0 ≤ Real.log (n : ℝ) := by linarith
  have w527486 : η ≤ x ^ (-(2 * Ab)) :=
    w749976.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_right _ _) (le_max_right _ _))))
  have w370142 : η ≤ x ^ (-hb) := w749976.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have w982261 : η ≤ x ^ (-((w793076 : ℝ) * b₀)) :=
    w749976.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_left _ _) (le_max_right _ _))))
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w358774
  have w872672 : η ≤ x⁻¹ := by
    refine w527486.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w932457 : η ≤ 1 / 10 ^ 4 := w872672.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) w501123)
  have w387727 : η ≤ 1 := by linarith
  obtain ⟨w219439, eq, eq₁, w775035, w911530, heq, w221230, heq2, hB⟩ :=
    hB x (le_trans (le_max_left _ _) hx) η w358774 w370142 n hn1 hn2
  obtain ⟨w169478, w690720⟩ := w851196.w368282 (n := n) w258206 w186227.le
  obtain ⟨w536068, h2b⟩ := w851196.w909197 w419106 w169846
  obtain ⟨w532320, hX⟩ := w851196.w883427 (n := n) w258206 w186227.le w458178 w387727
  have w238105 : w328809 + 2 * |C₁| + 8 ≤ b₀ := le_of_eq hb₀.symm
  have w055743 : 0 ≤ b := by rw [w700477, hb₀]; positivity
  have w872332 : 2 * w328809 + |w083559| + 14 ≤ b := by rw [w700477, hb₀]; linarith [abs_nonneg C₁, abs_nonneg a]
  have w373713 : 2 ≤ b₀ := by rw [hb₀]; linarith [abs_nonneg C₁]
  have w646417 : b₀ ≤ b := by rw [w700477]; linarith [abs_nonneg a, abs_nonneg w083559]
  have hab : a ≤ b := by rw [w700477, hb₀]; linarith [abs_nonneg C₁, abs_nonneg w083559, le_abs_self a]
  have w291078 : 1 ≤ ⌈(x ^ b) ^ 1000⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hx0 b) 1000)).ne'
  have h2h : (10 : ℝ) ^ 5 ≤ 2 ^ Nat.clog 2 (n ^ P) :=
    w748074.trans ((le_self_pow₀ w282104 (by omega)).trans w536068)
  have w240261 := w851196.w344898 hx3 w258206 hnx w186227.le w819175 w660189 hP2 h2b w238105
  have hnm := w851196.w990658 (κ := ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊) (N := w219439) (by linarith) w258206 hnx w186227.le w690720
    w911530 hC' w792233 w872332
  have hG : (⌈C₂ * Real.log n⌉₊ : ℝ) + 1 ≤ C₂ * Real.log n + 2 := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC₂ w262360)]
  have w028350 : Nonempty (w857495 (1 / 20) n (Nat.clog 2 (n ^ P))) := w124059 h2h
  refine ⟨n, Fin ⌈(x ^ b) ^ 1000⌉₊ × w949598 (Fin ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ × Fin w219439) (1 / 20) n
      (Nat.clog 2 (n ^ P)), inferInstance, inferInstance,
    ⟨(⟨0, w291078⟩, ((⟨0, w169478⟩, ⟨0, w775035⟩), Classical.choice w028350))⟩,
    fun α => w634396 η (1 / 20) n (Nat.clog 2 (n ^ P)) α.2, ⌈C₂ * Real.log n⌉₊, 6 * n,
    by linarith, le_rfl, ?_, ?_, fun ℓ k => w516824 _ _ _ _ ℓ.2 k, ?_, Nat.le_ceil _, ?_, ?_, ?_⟩
  · intro ℓ k hk
    exact w925081 w458178 (by norm_num) (by norm_num) ℓ.2 k hk
  · have hp := w378508 (Φ := Fin ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ × Fin w219439) (h₀ := Nat.clog 2 (n ^ P)) w458178 w932457 w258206
    exact ⟨fun ℓ k h1 h2 => hp.1 ℓ.2 k h1 h2, fun ℓ k hk => hp.2 ℓ.2 k hk⟩
  · exact w851196.v728609 (by linarith) w258206 hnx w186227.le w055743 w690720 w911530 hP2 h2b
      (Nat.ceil_lt_add_one (pow_nonneg (Real.rpow_nonneg hx0.le b) 1000)).le
  · linarith [hG, mul_nonneg hC₂ w262360]
  · exact (w851196.v050269 hK1 hC' w258206 (by linarith)).2
  intro w sc h hs w890153
  subst w890153
  have hsB : w864537 ce w010438 B x sc h := w920300.v468098.v426013.w924820 hx1 (le_max_left _ _) hs
  have hsS : w864537 ce (cS * ⌈b⌉₊) B x sc h := w920300.v468098.v426013.w924820 hx1 (le_max_right _ _) hs
  obtain ⟨hSt, hKs⟩ := hS (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hsS hn1 hn2 w373713 w646417 hab
    w358774 w982261 hnm.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hsS.w712866
  have w767044 : (0 : ℝ) ≤ h := by linarith
  have w646872 : 1 ≤ Real.log (h * sc.T) := by
    have h1 : Real.exp 1 ≤ h * sc.T := by
      have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ sc.T) w420040
      linarith [Real.exp_one_lt_d9, sc.w487912]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have w125416 := w920300.v468098.w167928.w456370.mono hx1 (show w333408 ≤ cS by omega) w286893 le_rfl hSt
  have w846707 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
  obtain ⟨ci⟩ := hB w sc h (2 / 5 * sc.T ^ (1 / 1000 : ℝ)) hsB le_rfl (by omega) (by linarith) le_rfl
  have hcop := w851196.w370964 hSt.step.ge (show 3000000 ≤ cS by omega) hSt.step.pow_le
  have w245098 := w851196.w804529 (G := ⌈C₂ * Real.log sc.n⌉₊) hC₂ w186227.le w607361 w221230 (Real.exp_pos _) hX hG
  have w752278 := w851196.w280611 hx1 w258206 hnx hK1 w941284 hP1 hP2 w536068 h2b hC₀.ge w437131 w458178 w527486
  have w800715 := w851196.w024038 hx1 (by linarith) hKx hnx h2b hP2 w914168.ge w458178 w527486
  haveI : Nonempty (Fin ⌈((sc.n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ × Fin w219439) := ⟨(⟨0, w169478⟩, ⟨0, w775035⟩)⟩
  refine ⟨w851196.v053995 w857782 w420040 (show cg + 1 ≤ cS by omega) hSt.w731378 w419106, ?_⟩
  refine w851196.w247870 w767044 (w851196.v050269 hK1 hC' w258206 (by linarith)).1 le_rfl hcop.2.1
    (w752278.trans (Real.rpow_le_rpow_of_exponent_le w282104 (neg_le_neg (le_abs_self C₁)))) hcop.2.2
    (w800715.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_abs_self A))))
    (hW (x := x) (w743383 := x ^ b₀) (Θ := x ^ b) (h₀ := Nat.clog 2 (sc.n ^ P)) (N := ⌈(x ^ b) ^ 1000⌉₊)
      (G := ⌈C₂ * Real.log sc.n⌉₊) (eq := eq) (eq₁ := eq₁) (e'' := eq₁ - 3 * (1200 * sc.n) - 6 * sc.n)
      (w725258 := C' * (sc.n : ℝ) ^ 2 * Real.log sc.n) (w007838 := C' * sc.n * Real.log sc.n)
      hx1 w125416 ⟨by linarith, by norm_num, by norm_num, w458178, by linarith, w258206, w532320⟩ w532320 (hX.trans w240261.2.2) ci
      (by linarith) (by linarith) (by positivity) hnm.2.1 ?d0 ?w277076 ?e0 (le_of_eq (by ring))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
      (Real.sqrt_nonneg _) ?v0 ?w694725 hnm.2.2.2 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos w282104 (by linarith)) (heq2.trans w240261.1) heq (w245098.2.2.2.trans heq)
      (by rw [w482795]; exact w245098.1) w245098.2.1 w245098.2.2.1
      (w851196.w332089 hx3 hnx w258206 w819175 heq2 w420040 w857782 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs) (Nat.le_ceil _) hcop.1 h2h w240261.2.1
      (w851196.w386604 hx3 hnx w258206 h2b w646872 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs)
      (w752278.trans (Real.rpow_le_one_of_one_le_of_nonpos w282104 (neg_nonpos.mpr (abs_nonneg _))))
      (w800715.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (abs_nonneg _)))))
  case d0 => exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC'.le w767044) (Nat.cast_nonneg _)) (sq_nonneg _)) w262360
  case w277076 =>
    calc _ = h * (C' * (Fintype.card ((Fin ⌈((sc.n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ × Fin w219439) × Fin (sc.n + 1)) : ℝ) *
          (sc.n : ℝ) ^ 2 * Real.log sc.n) := by ring
      _ ≤ h * x ^ b := mul_le_mul_of_nonneg_left hnm.2.2.1 w767044
  case e0 => exact mul_nonneg (mul_nonneg hC'.le (sq_nonneg _)) w262360
  case v0 => exact mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) w262360
  case w694725 =>
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) w262360)]
    exact le_of_eq (by ring)

end w920300.v468098.w784141
