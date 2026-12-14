module

public import P.M26907
public import P.M43910
public import P.M78483
public import P.M39691
public import P.M88004
public import P.M12655
public import P.M63852
public import P.M88770
public import P.M47746
public import P.M24371
public import P.M99746

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w413812

theorem v279246 {ι κ : Type} [Fintype ι] (s : Finset κ) (w682469 w446238 w414082 w496333 w341306 : ι → ℝ) (wt w772004 : κ → ℝ)
    (idx w529675 : κ → ι → ℝ) (I a₀ G n w915273 f w437510 w164545 D w258383 lq w761475 w082622 w079641 w558988 NE t : ℝ)
    (hI : (Fintype.card ι : ℝ) = I) (hI0 : 0 ≤ I) (ha₀ : 0 < a₀) (hG : 0 < G) (ht : 0 < t)
    (w497336 : 0 ≤ w082622) (w986768 : 0 ≤ NE) (w802460 : ∀ b, 0 ≤ w446238 b) (hwt : ∀ p ∈ s, 0 ≤ wt p)
    (w725415 : ∀ b, w682469 b + w446238 b * w496333 b / G - w164545 ≤ w341306 b)
    (w749115 : ∀ b, G * n * w915273 - w414082 b - G * n * f * w437510 ≤ w496333 b)
    (w531659 : ∀ b, w341306 b = ∑ p ∈ s, wt p * idx p b)
    (w947021 : ∀ p ∈ s, ∀ b, a₀ * idx p b - w772004 p ≤ w529675 p b)
    (w337904 : ∑ p ∈ s, wt p * ∑ b, w529675 p b ≤
      D - w258383 * a₀ * ∑ b, w446238 b + w082622 / 2 * a₀ * w558988 + I * a₀ / (3 * t))
    (hr : lq - n * w915273 - w761475 - w082622 ≤ w258383) (w463900 : w761475 + w082622 + n * f * w437510 ≤ w079641)
    (hce : w164545 ≤ 1 / (3 * t)) (hfe : ∑ p ∈ s, wt p * w772004 p ≤ a₀ / (3 * t)) (hsq : w558988 ≤ G * NE) :
    ∑ b, w682469 b ≤ D / a₀ - lq * ∑ b, w446238 b + ∑ b, (w446238 b * w414082 b / G + w079641 * w446238 b) + G * w082622 * NE + I / t := by
  have w595402 : 0 ≤ ∑ b, w446238 b := Finset.sum_nonneg fun b _ => w802460 b
  have w694113 : ∑ b, ∑ p ∈ s, wt p * w529675 p b = ∑ p ∈ s, wt p * ∑ b, w529675 p b := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hS1 : a₀ * ∑ b, w341306 b ≤ ∑ p ∈ s, wt p * ∑ b, w529675 p b + I * ∑ p ∈ s, wt p * w772004 p := by
    have e1 : a₀ * ∑ b, w341306 b = ∑ b, ∑ p ∈ s, wt p * (a₀ * idx p b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [w531659 b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ b, ∑ p ∈ s, wt p * (w529675 p b + w772004 p) =
        ∑ p ∈ s, wt p * ∑ b, w529675 p b + I * ∑ p ∈ s, wt p * w772004 p := by
      simp only [mul_add, Finset.sum_add_distrib, w694113, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by linarith [w947021 p hp b]) (hwt p hp)
  have hS2 : a₀ * ∑ b, w341306 b ≤ D - w258383 * a₀ * ∑ b, w446238 b + w082622 / 2 * a₀ * w558988 + 2 * (I * a₀ / (3 * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hfe hI0
    have e : I * (a₀ / (3 * t)) = I * a₀ / (3 * t) := by ring
    linarith
  have w578794 : ∑ b, w341306 b ≤ D / a₀ - w258383 * ∑ b, w446238 b + w082622 / 2 * w558988 + 2 * (I / (3 * t)) := by
    refine le_of_mul_le_mul_left ?_ ha₀
    have e : a₀ * (D / a₀ - w258383 * ∑ b, w446238 b + w082622 / 2 * w558988 + 2 * (I / (3 * t))) =
        D - w258383 * a₀ * ∑ b, w446238 b + w082622 / 2 * a₀ * w558988 + 2 * (I * a₀ / (3 * t)) := by
      field_simp
    rw [e]
    exact hS2
  have w465220 : ∀ b, w682469 b ≤ w341306 b - n * w915273 * w446238 b + w446238 b * w414082 b / G + n * f * w437510 * w446238 b + w164545 := by
    intro b
    have h2 : w446238 b * (G * n * w915273 - w414082 b - G * n * f * w437510) ≤ w446238 b * w496333 b :=
      mul_le_mul_of_nonneg_left (w749115 b) (w802460 b)
    have h3 : w446238 b * (G * n * w915273 - w414082 b - G * n * f * w437510) / G ≤ w446238 b * w496333 b / G :=
      div_le_div_of_nonneg_right h2 hG.le
    have e : w446238 b * (G * n * w915273 - w414082 b - G * n * f * w437510) / G =
        n * w915273 * w446238 b - w446238 b * w414082 b / G - n * f * w437510 * w446238 b := by
      field_simp
    linarith [w725415 b]
  have hsum : ∑ b, w682469 b ≤ ∑ b, w341306 b - n * w915273 * ∑ b, w446238 b + ∑ b, w446238 b * w414082 b / G +
      n * f * w437510 * ∑ b, w446238 b + I * w164545 := by
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => w465220 b
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hI] at h
    linarith
  have hr' : (lq - w761475 - w082622) * ∑ b, w446238 b ≤ (w258383 + n * w915273) * ∑ b, w446238 b :=
    mul_le_mul_of_nonneg_right (by linarith) w595402
  have hl' : (w761475 + w082622 + n * f * w437510) * ∑ b, w446238 b ≤ w079641 * ∑ b, w446238 b := mul_le_mul_of_nonneg_right w463900 w595402
  have w494006 : I * w164545 ≤ I * (1 / (3 * t)) := mul_le_mul_of_nonneg_left hce hI0
  have w227713 : w082622 / 2 * w558988 ≤ G * w082622 * NE := by
    have h1 : w082622 / 2 * w558988 ≤ w082622 / 2 * (G * NE) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 ≤ G * w082622 * NE := by positivity
    nlinarith
  have e1 : ∑ b, (w446238 b * w414082 b / G + w079641 * w446238 b) = ∑ b, w446238 b * w414082 b / G + w079641 * ∑ b, w446238 b := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : I / t = 3 * (I * (1 / (3 * t))) := by
    field_simp
  have w033666 : 2 * (I / (3 * t)) = 2 * (I * (1 / (3 * t))) := by ring
  rw [e1]
  linarith

open Classical in
theorem w760232 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
    (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (U : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) :
    w438198 (w761053 L) K₀ ((R.q₀ : ℝ) ^ 2) U f f =
      ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * w793670 (p.1.1.P : ℕ) (R.L' p).w196953 ((R.q₀ : ℝ) ^ 2) U f := by
  rw [w505031, R.w235113 (fun P c => w793670 P c ((R.q₀ : ℝ) ^ 2) U f)]
  have hfl : ⌊(R.q₀ : ℝ) ^ 2⌋₊ = R.q₀ ^ 2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl]

end w413812

open Classical in
theorem w497097.v044035 (hH : w883580.Field.v690086.w416668 L) (hR : w597149 L) (hC : w636409 (w761053 L)) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      ∑ b, w417772 (w761053 L) K₀ (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) ≤
        w231743.D / (w231743.h * w231743.x) - Real.log w231743.q * ∑ b, w917169 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) +
          ∑ b, (w917169 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) *
              v296260 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log w231743.x ^ 2 * w917169 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b)) +
          Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q *
            ∑ ν, (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η)) + w231743.I / Real.sqrt w231743.x := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := w497097.v038025 hH hR β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨C, hCK⟩ := hC K₀
  refine ⟨max c₁ c₂, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ w402844 (le_of_max_le_left w380836) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ w402844 (le_of_max_le_right w380836) w908345 w066321 c B
  obtain ⟨x₃, hx₃⟩ := w413812.w155355 (L := L) β₀ A a K₀ Q cH w908345 w402844 w066321 c B
  obtain ⟨x₄, w198760⟩ := w413812.w817643 (L := L) β₀ A a K₀ Q cH w908345 w402844 w066321 c B C
  obtain ⟨x₅, w694310⟩ := w413812.w927767 (L := L) β₀ A a K₀ Q cH w908345 w402844 w066321 c B
  refine ⟨max (max x₁ x₂) (max (max x₃ x₄) (max x₅ 2)), fun w231743 R hx => ?_⟩
  have hxa : max x₁ x₂ ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hxb : max (max x₃ x₄) (max x₅ 2) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hx1 : x₁ ≤ w231743.x := le_trans (le_max_left _ _) hxa
  have hx2 : x₂ ≤ w231743.x := le_trans (le_max_right _ _) hxa
  have hx3 : x₃ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxb
  have w501123 : x₄ ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxb
  have w238005 : x₅ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxb
  have w208328 : (2 : ℝ) ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxb
  have w005232 := hx₁ w231743 R hx1
  obtain ⟨w947021, -⟩ := hx₂ w231743 R hx2
  have w463900 := hx₃ w231743 R hx3
  have hce := w198760 w231743 R w501123
  have hfe := w694310 w231743 R w238005
  have w931973 : (1 : ℝ) ≤ w231743.x := by linarith
  have hxpos : 0 < w231743.x := by linarith
  have hT : (1 : ℝ) ≤ w231743.sc.T := by linarith [w231743.sc.w487912]
  have w236722 : (1 : ℝ) ≤ w231743.sc.T ^ c := one_le_pow₀ hT
  have hh : (1 : ℝ) ≤ w231743.h := le_trans w236722 w231743.w370779.w712866
  have ha₀ : 0 < w231743.a₀ := by
    show 0 < w231743.h * w231743.x
    exact mul_pos (by linarith) hxpos
  have hlo : 1 ≤ w231743.sc.lo :=
    le_trans (one_le_pow₀ (by nlinarith)) w231743.w370779.w406919
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) w231743.w835297
  have w365556 : 0 < R.w253013 := div_pos hη (by exact_mod_cast R.w309291)
  have hE : (1 : ℝ) < (a + 12) * cH + 10 * (a + 8) := by
    have : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
    nlinarith [R.w128842]
  have hxq : w231743.x < R.q₀ := by
    calc w231743.x = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hE
      _ ≤ R.q₀ := R.w313123
  have w717807 : Real.log w231743.x < Real.log R.q₀ := Real.log_lt_log hxpos hxq
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
  have w512847 : Real.exp (2 * Real.log R.q₀) ≤ (R.q₀ : ℝ) ^ 2 := by
    rw [show 2 * Real.log R.q₀ = Real.log ((R.q₀ : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have w800729 : ∀ c p, 0 ≤ w761053 L c p := by
    intro c p
    unfold w761053
    split_ifs <;> positivity
  have hF := fun b => w413812.w987025 R w931973 b
  have w802460 : ∀ b, 0 ≤ w917169 (Real.log w231743.x) (w231743.w664428 b) := fun b =>
    Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg (Real.log_nonneg w931973)
      fun u _ => mul_nonneg ((hF b).1 τ u) (Real.exp_pos _).le
  have hwt : ∀ p ∈ R.w361913, 0 ≤ w231743.w.w866283 p.1 := fun p _ => by
    show 0 ≤ Real.log (p.1.1.P : ℕ) / Fintype.card w231743.w.D
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (∑ ν : Fin w231743.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ν, (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc (∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
          ∑ w354584 : L ≃ₐ[ℚ] L, (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η)) :=
          Finset.sum_le_sum fun τ _ => w413812.w240561 w931973 ν τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key := w413812.v279246 (ι := Fin w231743.I) (κ := R.supp) R.w361913
    (fun b => w417772 (w761053 L) K₀ (Real.log w231743.x) (w231743.w664428 b))
    (fun b => w917169 (Real.log w231743.x) (w231743.w664428 b)) (fun b => v296260 (Real.log w231743.x) (w231743.w664428 b))
    (fun b => ∑ τ, ∫ u in Real.log R.q₀..2 * Real.log R.q₀, v758983 R.w253013 (Real.log R.q₀) w231743.sc.n (w231743.w664428 b) τ u)
    (fun b => w438198 (w761053 L) K₀ ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.w514909 b) (R.w514909 b))
    (fun p => w231743.w.w866283 p.1)
    (fun p => 8 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * (R.L' p).w368455 ((R.L' p).w646443 - (R.L' p).m₁) /
        (R.L' p).P * ((((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).w348346 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
    (fun p b => w793670 (p.1.1.P : ℕ) (R.L' p).w196953 ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.w514909 b))
    (fun p b => (R.L' p).v167553 (R.w147888 p.1 p.2 b))
    (w231743.I : ℝ) w231743.a₀ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) (w231743.sc.n : ℝ) (Real.log R.q₀) R.w253013
    (((w231743.K + 2 : ℕ) : ℝ) + 4)
    (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (w231743.sc.n : ℝ) ^ 2 * (((w231743.K + 2 : ℕ) : ℝ) + 1) *
      Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log w231743.x) / 10))
    w231743.D (R.r' * Real.log Q) (Real.log w231743.q) (3 * Real.log w231743.sc.lo) (Real.log Q) (Real.log w231743.x ^ 2)
    (∑ ν : Fin w231743.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u))
    (∑ ν, (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η))) (Real.sqrt w231743.x)
    (by simp) (Nat.cast_nonneg _) ha₀ (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.mpr hxpos) (Real.log_natCast_nonneg Q)
    (Finset.sum_nonneg fun ν _ => by positivity) w802460 hwt
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact w179321 (w761053 L) w800729 K₀ C hCK w365556 (Real.log_nonneg w931973) w717807 w512847 (w231743.w664428 b)
        (v758983 R.w253013 (Real.log R.q₀) w231743.sc.n (w231743.w664428 b)) h0 hn hs hst hj (w842339 hn) (w287663 h0)
        (fun τ u hu => w693939 w365556 τ hu) (fun τ => w248416 w365556 τ))
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact w701451 w365556 (Real.log_nonneg w931973) w717807.le h0 hn hs hst hj)
    (fun b => w413812.w760232 R _ _)
    (fun p _ b => by
      have h := w541013.w698569 (w947021 p b) ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀)
      have hsum : (∑ k : {k : R.w558414 // R.w600635 k = b}, R.S k.1) = R.w514909 b := by
        funext τ u
        simp only [Finset.sum_apply]
        exact w413812.w843734 R w931973 b τ u
      have hfb : (fun τ j => ∑ k : {k : R.w558414 // R.w600635 k = b}, (R.L' p).flat w231743.a₀ (R.S k.1) τ j) =
          R.w147888 p.1 p.2 b := by
        funext τ j
        exact (Finset.sum_subtype (Finset.univ.filter fun k => R.w600635 k = b) (fun k => by simp)
          (fun k => (R.L' p).flat w231743.a₀ (R.S k) τ j)).symm
      rw [hsum, hfb] at h
      exact h)
    w005232 (R.w013594 hlo) w463900 hce hfe hsq
  exact key

open Classical in
theorem w177254.w869233 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (w231743 : w177254 L β₀ A a c B) (hI : w231743.I = 0) (K₀ : ℕ)
    (C : ℝ) :
    ∑ b, w417772 (w761053 L) K₀ (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) ≤
      w231743.D / (w231743.h * w231743.x) - Real.log w231743.q * ∑ b, w917169 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) +
        ∑ b, (w917169 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) *
            v296260 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
          Real.log w231743.x ^ 2 * w917169 (Real.log w231743.x) (w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b)) +
        C * ∑ ν, (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η)) + w231743.I / Real.sqrt w231743.x := by
  have hN : w231743.N = 0 := by
    by_contra h
    have := (w231743.w683382 ⟨0, Nat.pos_of_ne_zero h⟩).isLt
    omega
  haveI : IsEmpty (Fin w231743.I) := by rw [hI]; infer_instance
  haveI : IsEmpty (Fin w231743.N) := by rw [hN]; infer_instance
  have hD := w413812.w285291 hN
  have hT : (1 : ℝ) ≤ w231743.sc.T := by linarith [w231743.sc.w487912]
  have hh : (1 : ℝ) ≤ w231743.h := le_trans (one_le_pow₀ hT) w231743.w370779.w712866
  have hx : 0 < w231743.x := by
    have h1 := w231743.sc.w098468
    rw [w231743.w370779.n_eq] at h1
    exact Nat.ceil_pos.mp h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hI, Nat.cast_zero, zero_div, mul_zero, sub_zero,
    add_zero]
  exact div_nonneg hD (by positivity)

end w920300
