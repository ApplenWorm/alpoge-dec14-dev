import P.M58982

noncomputable section
namespace w439130.w906888.w682013.v992012.w383170
open NumberField NumberField.mixedEmbedding Module w439130.w906888 w439130.w906888.w827852
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem w470841 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : w824881 b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ / G + 1) ∧
      house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨w514821, b', w637352, hb'⟩ := hb
  have hli : LinearIndependent ℚ (fun i => (b i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun z => Algebra.trace ℚ F (b' i * z)) hg
    simpa [Finset.mul_sum, map_sum, map_smul, w637352] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  have hB : ∀ i, B i = (b i : F) := fun i => by simp [B]
  have w430188 : ∀ j, B.repr ξ j = Algebra.trace ℚ F (b' j * ξ) := by
    intro j
    conv_rhs => rw [← B.sum_repr ξ]
    simp [Finset.mul_sum, map_sum, hB, w637352]
  have w736210 : 0 < G := by linarith
  refine ⟨fun i => ⌊B.repr ξ i⌋, fun i => ?_, ?_⟩
  · have w557352 : house (b' i) ≤ 4 / G := by
      rw [le_div_iff₀ w736210]
      exact hb' i
    have hr : |((B.repr ξ i : ℚ) : ℝ)| ≤ 4 * finrank ℚ F * house ξ / G := by
      rw [w430188]
      calc _ ≤ finrank ℚ F * house (b' i * ξ) := w505985 _
        _ ≤ finrank ℚ F * (house (b' i) * house ξ) := by gcongr; exact house_mul_le _ _
        _ ≤ finrank ℚ F * (4 / G * house ξ) := by gcongr; exact house_nonneg _
        _ = 4 * finrank ℚ F * house ξ / G := by ring
    have h1 : (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) ≤ ((B.repr ξ i : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le (B.repr ξ i)
    have h2 : ((B.repr ξ i : ℚ) : ℝ) - 1 < (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast Int.sub_one_lt_floor (B.repr ξ i)
    have h3 : ((⌊B.repr ξ i⌋ : ℤ) : ℝ) = (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, abs_le]
    constructor <;> linarith [le_abs_self ((B.repr ξ i : ℚ) : ℝ), neg_abs_le ((B.repr ξ i : ℚ) : ℝ)]
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) =
        ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) :=
          mul_le_mul ((w268413 _).trans hq) (w514821 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _

theorem w119756 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * w836812 F) := by
  set I : FractionalIdeal (𝓞 F)⁰ F := ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
  have hI : I ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    exact differentIdeal_ne_bot
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (w836812 F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, w836812, mul_div_cancel₀ _ hd.ne',
      Real.exp_log hD]
    push_cast [Nat.cast_natAbs]
    rfl
  obtain ⟨u, hu, w108786⟩ := w913053 F I (fun _ => Real.exp (w836812 F)) hI
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ : 0 < w640820 F := by unfold w640820; positivity
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro rfl
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h := (w108786 w).1
    simp only [map_zero] at h
    have : 0 < w640820 F * Real.exp (w836812 F) := mul_pos hμ (Real.exp_pos _)
    linarith
  · refine w220405 fun w => (w108786 w).2.trans (le_of_eq ?_)
    rw [w640820, show 2 * w836812 F = w836812 F + w836812 F by ring, Real.exp_add]
    ring

theorem w930407 (d : ℕ) (hd : 1 ≤ d) : (Nat.clog 2 d : ℝ) ≤ 1 + 3 / 2 * Real.log d := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 1 := by omega
    subst this
    simp
  · have hc : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) h
    obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 d = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d) (by omega)
    rw [ht] at hlt
    change 2 ^ t < d at hlt
    have hlt' : (2 : ℝ) ^ t < d := by exact_mod_cast hlt
    have w463900 : (t : ℝ) * Real.log 2 < Real.log d := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hlt'
    have h2 := Real.log_two_gt_d9
    rw [ht]
    push_cast
    have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith

theorem w114455 (d : ℕ) (hd : 1 ≤ d) (j : ℕ) :
    (d : ℝ) ^ (Nat.clog 2 d + j) ≤ Real.exp ((j + 1 + 3 / 2 * Real.log d) * Real.log d) := by
  have w579870 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have he : (d : ℝ) ^ (Nat.clog 2 d + j) = Real.exp (((Nat.clog 2 d + j : ℕ) : ℝ) * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log w579870]
  rw [he]
  apply Real.exp_le_exp.2
  have hc := w930407 d hd
  push_cast
  nlinarith

theorem w697400 {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) {G z h : ℝ} (hG : 1 ≤ G)
    (hz : 2 * Real.log (2 * G) ≤ z) (w767044 : 0 ≤ h) (hh : h ≤ 2 * d * G) :
    (k : ℝ) ^ (Nat.clog 2 k + 1) * Real.exp (Real.log k * (1 + Real.log k / 2)) * (d * h) ≤
      Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := by
  have w579870 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have w431514 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have w394241 : Real.log k ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos k with rfl | w532320
    · simpa using hL
    · exact Real.log_le_log (by exact_mod_cast w532320) (by exact_mod_cast hk)
  have hA : (k : ℝ) ^ (Nat.clog 2 k + 1) ≤ (d : ℝ) ^ (Nat.clog 2 d + 1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) _).trans
      (pow_le_pow_right₀ w579870 (by have := Nat.clog_mono_right 2 hk; omega))
  have hB : Real.exp (Real.log k * (1 + Real.log k / 2)) ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hC : (d : ℝ) * h ≤ 2 * d ^ 2 * G := by nlinarith
  have hP := w114455 d hd 3
  push_cast at hP
  have w688451 : (0 : ℝ) < 2 * G := by linarith
  calc (k : ℝ) ^ (Nat.clog 2 k + 1) * Real.exp (Real.log k * (1 + Real.log k / 2)) * (d * h)
      ≤ (d : ℝ) ^ (Nat.clog 2 d + 1) * Real.exp (Real.log d * (1 + Real.log d / 2)) * (2 * d ^ 2 * G) :=
        mul_le_mul (mul_le_mul hA hB (Real.exp_pos _).le (by positivity)) hC
          (mul_nonneg (by positivity) w767044) (by positivity)
    _ = 2 * G * ((d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp (Real.log d * (1 + Real.log d / 2))) := by
        rw [show Nat.clog 2 d + 3 = (Nat.clog 2 d + 1) + 2 by ring, pow_add]
        ring
    _ ≤ 2 * G * (Real.exp ((3 + 1 + 3 / 2 * Real.log d) * Real.log d) *
          Real.exp (Real.log d * (1 + Real.log d / 2))) := by
        gcongr
    _ = 2 * G * Real.exp ((3 + 1 + 3 / 2 * Real.log d) * Real.log d +
          Real.log d * (1 + Real.log d / 2)) := by rw [Real.exp_add]
    _ ≤ 2 * G * Real.exp (100 * (1 + Real.log d) ^ 2) := by
        gcongr
        nlinarith
    _ = Real.exp (Real.log (2 * G) + 100 * (1 + Real.log d) ^ 2) := by
        rw [Real.exp_add, Real.exp_log w688451]
    _ ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := Real.exp_le_exp.2 (by linarith)

theorem w940816 {d : ℕ} (hd : 1 ≤ d) {G z h : ℝ} (hG : 1 ≤ G)
    (hz : 2 * Real.log (2 * G) ≤ z) (hh : h ≤ Real.exp z) :
    4 * d * h / G + 1 ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := by
  have w736210 : 0 < G := by linarith
  have w688451 : (0 : ℝ) < 2 * G := by linarith
  have w579870 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have e2 : Real.exp (2 * Real.log (2 * G)) = (2 * G) ^ 2 := by
    rw [two_mul (Real.log _), Real.exp_add, Real.exp_log w688451]
    ring
  have w134867 : (2 * G) ^ 2 ≤ Real.exp z := e2 ▸ Real.exp_le_exp.2 hz
  set t := Real.exp z / (2 * G) with ht
  have w038255 : 1 ≤ t := by
    rw [ht, le_div_iff₀ w688451]
    nlinarith
  have hrhs : Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) =
      Real.exp (100 * (1 + Real.log d) ^ 2) * t := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log w688451, ht]
    field_simp
  have hlhs : 4 * d * h / G + 1 ≤ (8 * d + 1) * t := by
    have h1 : 4 * d * h / G ≤ 8 * d * t := by
      rw [ht, div_le_iff₀ w736210]
      have : 8 * (d : ℝ) * (Real.exp z / (2 * G)) * G = 4 * d * Real.exp z := by
        field_simp
        ring
      rw [this]
      nlinarith
    nlinarith
  have hd' : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log w579870).symm
  have w619423 : 8 * (d : ℝ) + 1 ≤ Real.exp (100 * (1 + Real.log d) ^ 2) := by
    have w715732 : Real.exp (100 + Real.log d) ≤ Real.exp (100 * (1 + Real.log d) ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_add, ← hd'] at w715732
    have := Real.add_one_le_exp (100 : ℝ)
    have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  rw [hrhs]
  exact hlhs.trans (mul_le_mul_of_nonneg_right w619423 (by linarith))

theorem v022012 {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n) {l H : ℝ} (hl : 0 ≤ l) (hH : 1 ≤ H)
    (w119380 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l)) :
    3 * Real.log (2 * (32 * (d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp l * H)) ≤
      40 * (n : ℝ) ^ 3 * ((1 + Real.log d) ^ 2 + l) := by
  have w579870 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hc := w930407 d hd
  have hN : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have w463900 : Real.log (2 * (32 * (d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp l * H)) =
      6 * Real.log 2 + ((Nat.clog 2 d : ℝ) + 3) * Real.log d + l + Real.log H := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_exp, h32]
    push_cast
    ring
  rw [w463900]
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  set N := (n : ℝ) ^ 3
  have p1 : Real.log d ≤ N * Real.log d := by nlinarith
  have p2 : Real.log d ^ 2 ≤ N * Real.log d ^ 2 := by nlinarith [sq_nonneg (Real.log d)]
  have w042049 : l ≤ N * l := by nlinarith
  have w182631 : (Nat.clog 2 d : ℝ) * Real.log d ≤ (1 + 3 / 2 * Real.log d) * Real.log d :=
    mul_le_mul_of_nonneg_right hc hL
  have w682313 : N * Real.log 2 ≤ 7 / 10 * N := by nlinarith
  nlinarith

end w439130.w906888.w682013.v992012.w383170
