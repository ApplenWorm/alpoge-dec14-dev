import P.M36416
import P.M53846

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w790156.w178017
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

theorem w225212 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (w597482 : 0 ≤ Y) (hY : Y ≤ J)
    (w513829 : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have w504903 : 0 < t := by linarith
  have w207593 : 0 < t ^ 17 := pow_pos w504903 17
  have w214124 : 0 ≤ X := le_trans (by positivity) hX
  have w847787 : 0 ≤ J := le_trans (by positivity) w513829
  rw [le_div_iff₀ w207593]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY w597482 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 w214124]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg w214124 w214124)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL w214124 (w214124.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 w847787

theorem w819754 (t L : ℝ) (k : ℕ) (w426652 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have w504903 : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have w420966 : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have w694113 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right w426652 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem w225716 : w781066 := by
  intro w685318 w467514 w155199 w512847 hK A d n W 𝔖 h𝔖 hc
  have hB := W.w886819
  have w426652 : (20 : ℝ) ≤ W.t := by
    have h := hB.w959163.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.w845750
  have w737277 : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.w376248; omega)).trans tb
  have w571582 : 0 < W.J := by have := hB.w310904; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.w310904; linarith
  have w708215 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) w426652 4
    have := w737277 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have w240326 : W.t ^ 2 ≤ 2 * W.J := by have := w737277 2 (by norm_num); linarith
  have w319986 : W.t ^ 3 ≤ W.J := w737277 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.w152852 y ∧ w904492.w327685 y W.w690414 ∧ d.D y ≤ (1 + W.w676101) * ((j : ℕ) + 1) * w927159 W.t W.Λ * z + W.w513643 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * w473136 W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ w403962.w515762 W.J, P ∉ B → ∃ E, w403962.w239044 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.w420401 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.w302694) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := w467514 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := w467514 W j (W.t ^ 2) le_rfl w240326
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B w310462 using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with w100873
  have w366019 : (Ball.card : ℝ) ≤ (w473136 W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * w473136 W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (w310462 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have w000344 : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have w099857 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) w099857
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [w000344]
    have w430291 : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right w430291 (by positivity)
    have hP0 : (0 : ℝ) ≤ w473136 W.J := Nat.cast_nonneg _
    have w694113 := mul_le_mul_of_nonneg_right e1 hP0
    have w314734 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * w473136 W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (w473136 W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, w054873⟩ := w685318 W.J w708215 Ball w366019
  have hsub : ∀ P ∈ w403962.w515762 W.J \ Ball, P ∈ w403962.w515762 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((w682037 W.b W.t : ℝ≥0) : ℝ) = ((w682037 W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have w605702 : W.t ^ W.b ≤ ((w682037 W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    w888671 := W.c₀
    w872210 := W.hA
    w473136 := w403962.w515762 W.J \ Ball
    w475238 := ⌈W.J ^ 10⌉₊
    w768481 := 11 * W.t
    w535101 := fun P hP => ⟨(w054873 P (hsub P hP)).2.2.1, (w054873 P (hsub P hP)).2.2.2.trans (by linarith [hB.w115411])⟩
    lam := (w682037 W.b W.t : ℝ≥0)
    κ := w927159 W.t W.Λ
    κ₁ := w394330 W.t W.Λ
    κ' := w560388.w262536 (v066965 W.t) W.Λ
    w963999 := le_trans (by positivity) hKW.1
    w199728 := W.w721885
    w515110 := W.ζ
    w530544 := W.ζ'
    w026591 := fun P hP => (w512847 W P (hsub P hP)).1
    w934632 := by
      intro P hP
      exact (w512847 W P (hsub P hP)).2.2.2
    isExact := fun P hP => (w512847 W P (hsub P hP)).2.1
    w716270 := by
      intro P hP
      exact (w512847 W P (hsub P hP)).2.2.1
    w249695 := W.w832852
    w305037 := by
      intro P hP
      exact (w155199 W).1 P (hsub P hP)
    sizes := 𝔖
    w261875 := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    w854715 := W.w690414
    w355152 := W.w676101
    w192396 := W.w513643
    w262189 := W.w302694
    w954447 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := w310462 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun w982678 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, w982678⟩⟩
    w128037 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    w710886 := W.J ^ 3
    η := W.J⁻¹ ^ 2
    w366885 := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    w890138 := pow_pos (inv_pos.2 w571582) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { w300989 := hcard
      w110781 := fun P hP => ⟨(w054873 P (hsub P hP)).1, (w054873 P (hsub P hP)).2.1⟩
      w475238 := Nat.le_ceil _
      w768481 := rfl
      w888671 := hB.w959163.2.2
      lam := ?_
      w001460 := ?_
      w199728 := ?_
      w249695 := ?_
      w854715 := Nat.floor_le (pow_nonneg t0 _)
      w355152 := rfl
      w192396 := ?_
      w262189 := ?_
      w954447 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      w128037 := rfl
      w710886 := rfl
      η := rfl }
  · show ((w682037 W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((w682037 W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ w927159 W.t W.Λ ∧ w927159 W.t W.Λ ≤ w560388.w262536 (v066965 W.t) W.Λ ∧
      w560388.w262536 (v066965 W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * w927159 W.t W.Λ ∧
      w560388.w262536 (v066965 W.t) W.Λ ≤ 2 / 5 * ((w682037 W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.w721885 ∧ W.w721885 ≤ √(2 * n) * ((w682037 W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold w178017.w721885 v066965
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((w682037 W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((w682037 W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.w832852 k s ∧ W.w832852 k s ≤ n * ((w682037 W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (w155199 W).2 k s hk hs0 hs
  · show 0 ≤ W.w513643 ∧ W.w513643 ≤ ((w682037 W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.w513643 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold w178017.w513643
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have w739633 : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.w376248; omega)
      have w164070 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right w426652 w164070
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := w739633
    have w011952 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := w737277 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right w426652 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact w225212 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.w972475 w011952 c0 hB.w959163.2.2 w605702
  · show W.w302694 ≤ ((w682037 W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold w178017.w302694
    have w957859 : 5 ≤ W.b := by have := hB.w376248; omega
    refine w819754 W.t _ (W.b - 5) w426652 (by have := hB.w376248; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel w957859]
    exact w605702

end w439130.E.w790156.w178017
