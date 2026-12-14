import P.M18619

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w398372

theorem w503325 {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have w713276 : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ w713276)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by
          rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

theorem w628801 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ}
    {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem w310223 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ w370835 (s - (c : 𝓞 F)) ∧ w370835 (s - (c : 𝓞 F)) ≤
        Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F,
      w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => w628801 w h1 h2 hs
  have w462571 : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← w462571]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤
      (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← w462571]
    gcongr with w
    linarith [(hb w).2]
  unfold w370835 w439130.v023688
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity)
        (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith

theorem w847700 {A : v166225} {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) : w225675 y ≤ R :=
  (w438137.2 hy).w694196.w847700 R.cast_nonneg A.v296260.le

theorem w257955 {A : v166225} {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) : w225675 y.w219048 ≤ R :=
  (w560912.w257955 (L := A.M.Sub Unit) A.v296260 y).trans (w847700 hy)

theorem w491130 {A : v166225} {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) : |y.v463997| ≤ R :=
  (w560912.w446041 (L := A.M.Sub Unit) A.v296260 y).trans (w847700 hy)

theorem w925438 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L)
    (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem w716618 (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), w673537 F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K),
        w673537 F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * w894435 (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with w004168
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have w575453 : 0 ≤ w894435 (4 * K + 1) := by
    unfold w894435
    exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), w673537 F (j + 2) 1 + w673537 F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * w894435 (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have w706711 : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := w818903 (show j + 2 ≤ 4 * K + 1 by omega)
    have w066881 := w818903 (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold w673537 w155948
    push_cast
    rw [← w004168]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left w706711 (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have w560602 := mul_le_mul_of_nonneg_left w706711 (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem w602798 (K : ℕ) : (K : ℝ) * w894435 (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : w894435 (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [w894435, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem w441884 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ}
    (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (w702812 : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have w073250 : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at w702812; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (w073250.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem w422231 (A : v166225) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] :
    A.B.w199037 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (w257410.w465640 w257410.w762388 (A.B.w087250 ℓ ⊥).1 bot_le
    (by rw [(A.B.w087250 ℓ ⊥).2, w257410.w725224, w322504.w629957])).symm

end w398372

open w398372 in
theorem w827897 : w398372 := by
  intro w105017 w123472 hDiv w960514 w686411 w961347 w388331 A hA
  refine ⟨fun C s Q hs hQ => ⟨(w686411 A C s Q hs hQ).1, (w686411 A C s Q hs hQ).2.1⟩, ?_, fun C =>
      w388331 A C⟩
  intro k R H N z C q m R' s y hy hyR w285364 hN hcop w115161
  set Q : ℕ := (q : ℕ) ^ m with w880091
  set n := (A.v132842 q).v885041 y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have w669174 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have w894379 : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [w880091]
  have w143865 : (A.v132842 q).w907786 n = 0 := ((A.v132842 q).w453492 y y).2.1
  have hst : A.B.v776336 q n := hA.1.nu q y hy
  have w767044 := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.v129527) * (Q : A.v129527) : A.v129527) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos w669174] at h1
    rw [← w894379] at w115161
    nlinarith
  have w296358 : IsCoprime s (Q : A.v129527) := by simpa [w880091] using hcop
  have w682728 : house (s : A.F) ≤ Q := by rw [w894379]; linarith
  have w601594 : ∀ e, A.B.tow058570.v968609 (C.E.w915440 e) :=
      fun e => (C.E.w686196 (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, w501155, mean, steps, w621118⟩ := w686411 A C s Q hs hQ
  obtain ⟨𝔓, x, w999793, hx, tor⟩ := w961347 A C s Q hA hs hQ w296358
  have w598452 : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, w573381⟩ := w999793 q hq
    have hu : s - (N v : A.v129527) * (Q : A.v129527) ≠ 0 := sub_ne_zero.2 (hs v)
    refine w503325 q.2 hu ?_ w573381
    exact w441884 q.2 w285364 (hN v) (C.le v) hcop w115161
  have hsum := w105017 A q n (w029595 C s Q) (k * R) w143865 fin w501155
  have w114966 := w123472 A C.E q n w143865
  have ev := fun j => w960514 A q n s Q j (C.E.w915440 (j + 1)) 𝔓 hA hst hQ w296358 w682728 (w601594 _) w598452
  have w269440 := fun j => hDiv A q n s Q j (C.E.w915440 j) hA hst hQ w296358 w682728 (w601594 _)
  have step : ∀ j : ℕ, -w653858 A q n ((w029595 C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      w653858 A q n (C.E.w915440 j) - w653858 A q n (C.E.w915440 (j + 1)) -
      Real.log Q * (w322504.w553964 (C.E.w915440 j) - j * w322504.w553964
          ((w029595 C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.w901952 ℓ (w904492.w781849 (s, (Q : A.v129527)) (j + 1))
          (C.E.w915440 (j + 1))).toReal +
      (w673537 A.F (j + 2) 1 + w673537 A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := w269440 j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at A1
  have w033192 : ∑ j ∈ Finset.range (2 * (k * R)), w653858 A q n (C.E.w915440 j) -
      ∑ j ∈ Finset.range (2 * (k * R)), w653858 A q n (C.E.w915440 (j + 1)) =
      w653858 A q n (C.E.w915440 0) - w653858 A q n (C.E.w915440 (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at w621118
  rw [← hsum, w033192, w621118] at A1
  have w181890 : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  rw [w181890, C.w634693] at w114966
  simp only [C.w501155, Finset.sum_neg_distrib] at w114966
  have w312765 : w653858 A q n (C.E.w915440 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (w601594 0)
    have w277002 : A.B.w689796 q (C.E.w915440 0) n = 0 := by
      rw [v747052.Sub.w791961 (C.E.w915440 0) ⊥, w585747.w689796, w422231, v556251.w753899 n.pt.2]
    unfold w653858
    rw [w277002, mul_zero, add_zero]
    exact d0
  have w467459 := w716618 A.F (k * R)
  have w104936 := w602798 (k * R)
  set f := w029595 C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with w842274
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at w114966 w467459 w104936
  have w656131 : ∀ v, w904492.w327685 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.w501155, C.range] at this
  have hmf := w491130 w501155
  have w581550 := w257955 w501155
  rw [hK] at hmf w581550
  have w262360 : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have w450383 : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have w606045 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have w055025 : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have w079641 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos w669174]
      exact le_mul_of_one_le_left w669174.le w606045
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos w669174]
      exact mul_le_mul_of_nonneg_right w055025 w669174.le
    obtain ⟨lo, hi⟩ := w310223 (s := s) hQ h1 h2 (by rw [w894379]; exact w115161)
    have cast : s - ((N v * Q : ℤ) : A.v129527) = s - (N v : A.v129527) * (Q : A.v129527) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, w838305⟩ := hx v
    have := mul_nonneg w532320 w262360
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.v463997) * (R - (z v).v463997) - w225675 f.w219048 * w225675 (z v).w219048| ≤
      5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.v463997| ≤ 2 * (k * R) :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).v463997| ≤ 2 * R :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg w221876]; linarith [w491130 (w656131 v)])
    have a3 := w257955 (w656131 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul w581550 a3 (w603083 _) (by positivity)
    have w042049 := mul_nonneg (w603083 f.w219048) (w603083 (z v).w219048)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg w042049]
    linarith
  have key := w925438 t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.v463997) * (R - (z v).v463997) - w225675 f.w219048 * w225675 (z v).w219048) w450383 hM
  have w459969 : ∑ v, ((k * R + f.v463997) * (R - (z v).v463997) - w225675 f.w219048 * w225675 (z v).w219048) =
      (k * R + f.v463997) * (k * R - f.v463997) - w225675 f.w219048 * ∑ v, w225675 (z v).w219048 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [w459969] at key
  have w254702 := w560912.w643623 (L := A.M.Sub Unit) A.v296260 f
  have alg : -t * (w225675 f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.v463997) * (k * R - f.v463997) -
      w225675 f.w219048 * ∑ v, w225675 (z v).w219048) = t * (w225675 f.w219048 * (∑ v, w225675 (z v).w219048 - w225675 f.w219048)) := by
    rw [show w225675 f ^ 2 = w225675 f.w219048 ^ 2 + f.v463997 ^ 2 by linarith]
    ring
  have w119461 : t = m * Real.log (q : ℕ) := by rw [ht, w894379, Real.log_pow]
  have w053627 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 w053627) (mul_nonneg (sq_nonneg (R : ℝ)) w262360)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) =
        5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have w172752 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) w262360
      rw [this]
      linarith
    · have w578897 : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, w578897⟩)).trans (C.le ⟨0, w578897⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [w842274, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) :=
          Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left w053627 (mul_nonneg (sq_nonneg (R : ℝ)) w262360)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have w032394 : 0 ≤ w023137 2000 k R H := by unfold w023137; positivity
  have w471273 : w023137 2000 k R H ≤ (k + 1) * w023137 2000 k R H :=
      le_mul_of_one_le_left w032394 (by linarith)
  have w570746 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * w445411 A.F := by unfold w445411; positivity
  have w760858 : w023137 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 *
      (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold w023137; ring
  have w845094 : ((k : ℝ) * R) ^ 2 * w445411 A.F =
      100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold w445411; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at w104936
  rw [← w119461]
  linarith

end w439130.w906888.w682013.v992012
