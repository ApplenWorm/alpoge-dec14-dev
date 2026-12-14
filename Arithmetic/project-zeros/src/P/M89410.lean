module

public import P.M39691
public import P.M78216
public import P.M91300
public import P.M11702
public import P.M42036
public import P.M02951
public import P.M08279
public import P.M07619
public import P.M33625
public import P.M41365
public import P.M33990

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w497097.v169393 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      w530770 (R.w654339 X ⊞₂ R.w350316 X w698149) (R.w367924 X w698149) ≤ R.w141361 + w231743.I * w231743.x ^ (-9 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨cN, hN⟩ := w497097.w652467 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w809109, hL⟩ := w541013.w595672 (L := L) hH 4 1
  obtain ⟨w625762, hB⟩ := w983551.w483221 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cF cN) (max w809109 8), fun w402844 hc w908345 w066321 c B => ?_⟩
  have hcF : cF ≤ w402844 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have w133564 : cN ≤ w402844 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w916902 : w809109 ≤ w402844 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have w139572 : 8 ≤ w402844 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨w943003, hxF⟩ := hF w402844 hcF w908345 w066321 c B
  obtain ⟨w763874, w254376⟩ := hN w402844 w133564 w908345 w066321 c B
  refine ⟨max (max w943003 w763874) (max w625762 (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun w231743 R hx X w698149 w073787 => ?_⟩
  have w163009 : w943003 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w275712 : w763874 ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have w553116 : w625762 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have w117650 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ w231743.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have w110546 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have w622675 : 100 ≤ w231743.x := by nlinarith
  have hx0 : 0 < w231743.x := by linarith
  have hx1 : 1 ≤ w231743.x := by linarith
  haveI := w231743.w107780
  obtain ⟨w332825, w480175, w070211, w577631, w884212, w231721, w928920, -, w549915, w877104, w585466, w488933⟩ := hxF w231743 R w163009
  obtain ⟨-, -, -, -, -, w632604⟩ := w254376 w231743 R w275712 X w698149 w073787
  have hX1 := hB w908345 w402844 w066321 c B w231743 R w553116
  have w926297 : w767388 L ⟨R.q₀, R.w639599⟩ := by
    show ¬ ((R.q₀ : ℕ) : ℤ) ∣ NumberField.discr L
    intro hdvd
    have w713276 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : R.q₀ ≤ (NumberField.discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr w713276) this
    have h2 : ((NumberField.discr L).natAbs : ℤ) ≤ K₀ := by
      rw [Int.natCast_natAbs]; exact R.w155178
    have h3 := R.w101647
    omega
  obtain ⟨p₀, hp₀⟩ := w792438.w061108 ⟨R.q₀, R.w639599⟩ w926297
  have hP : (p₀.1.P : ℕ) = R.q₀ := by rw [hp₀]
  have hmem : p₀ ∈ R.supp := (R.mem_supp p₀).2 (Or.inl ⟨by rw [hP]; exact R.w101647,
    by rw [hP]; exact Nat.le_self_pow two_ne_zero _⟩)
  set p : R.supp := ⟨p₀, hmem⟩ with w008784
  have hPp : (p.1.1.P : ℕ) = R.q₀ := hP
  set E : w541013 L := R.L' p with hE
  have w034648 : E.v364617 w402844 := R.w487660 p₀ hmem
  have w203611 : E.P = R.q₀ := hP
  set f : R.w558414 → w541013.w263970 L := fun k => E.flat w231743.a₀ (R.S k) with w059655
  have w132343 : ∀ (b : Fin w231743.I) τ u, ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k : {k : R.w558414 // R.w600635 k = b},
      R.S k.1 (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤ (w231743.w246276 : ℝ) / 2 := by
    intro b τ u
    have := w480175 p b τ u
    simpa only [w317590.w173056 R.w600635 b] using this
  have w669044 : ∀ (b : Fin w231743.I) τ u, ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k : {k : R.w558414 // R.w600635 k = b},
      R.S k.1 (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤ w231743.sc.n := by
    intro b τ u
    have := w070211 p hPp b τ u
    simpa only [w317590.w173056 R.w600635 b] using this
  have w598843 : (0 : ℝ) ≤ w231743.w246276 / 2 := by positivity
  have w858944 : ∀ k τ j, f k τ j ≤ w231743.w246276 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ w231743.w246276 / 2 :=
      w317590.w276304 (w332825 p (R.w600635 k)) w598843 (w132343 (R.w600635 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ w231743.w246276 := by linarith [show (0 : ℝ) ≤ w231743.w246276 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have hdisj : ∀ k k', k ≠ k' → R.w600635 k = R.w600635 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 :=
    fun k k' w058584 hb τ j h0 => w317590.w146585 (w332825 p (R.w600635 k))
      (k := ⟨k, rfl⟩) (k' := ⟨k', hb.symm⟩) (fun h => w058584 (congrArg Subtype.val h)) τ j h0
  have w730263 : ∀ b V, E.w454603 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.w600635 k₁ = b), f k₁ τ j) V ≤
      w231743.sc.n := by
    intro b V
    have h := w317590.w233219 (w332825 p b) (w669044 b) V
    have he : (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.w600635 k₁ = b), f k₁ τ j) =
        (fun τ j => ∑ k : {k : R.w558414 // R.w600635 k = b}, E.flat w231743.a₀ (R.S k.1) τ j) := by
      funext τ j; exact w317590.w173056 R.w600635 b (fun k => f k τ j)
    rw [he]; exact_mod_cast h
  have ha := R.w128842
  have w081952 : (1 : ℝ) ≤ R.Z := by linarith [R.w472339]
  have w533376 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w862283 : w231743.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ w533376
    have h3 : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.w357577]
  have w859824 : w231743.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ w862283
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have w501123 : w231743.x ^ (4 : ℕ) ≤ R.Z := (pow_le_pow_right₀ hx1 (by norm_num)).trans w859824
  have w019326 : R.Z ≤ R.Z ^ 4 := le_self_pow₀ w081952 (by norm_num)
  have w094024 : (w231743.I : ℝ) ≤ R.Z := by
    refine w231743.w420302.trans (le_trans ?_ w862283)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w232948 : 0 < Real.log w231743.x := Real.log_pos (by linarith)
  have w246520 : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have w254087 : 1 ≤ w231743.w246276 := by
    unfold w177254.w246276; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have w176121 : (w231743.w246276 : ℝ) ≤ R.Z := by
    have h1 : (w231743.w246276 : ℝ) < w231743.x * Real.log w231743.x ^ 2 + 1 := by
      unfold w177254.w246276; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x * w231743.x ^ 2 := by gcongr
    have h3 : w231743.x * w231743.x ^ 2 + 1 ≤ w231743.x ^ 4 := by nlinarith
    linarith
  have w334549 : (100 : ℝ) ≤ R.q₀ := by
    have h1 : w231743.x ≤ w231743.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      conv_lhs => rw [← Real.rpow_one w231743.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1
        (by have : (0 : ℝ) ≤ (a + 12) * cH := by positivity
            linarith)
    linarith [R.w313123]
  have hτ : R.sc'.τ ≤ 1 := w883580.Field.v690086.w527593.w992493 R.sc'
  have hD1 : (1 : ℝ) ≤ Fintype.card w231743.w.D := by rw [← w883580.Field.v690086.w527593.w166329 w231743.w]; exact w110546
  have w492324 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
  have w402867 : (R.q' : ℝ) ≤ w231743.q := by
    have w190203 : (0 : ℝ) ≤ w231743.q := Nat.cast_nonneg _
    have h1 : (R.q' : ℝ) ≤ Fintype.card w231743.w.D * R.q' := le_mul_of_one_le_left w492324.le hD1
    have h2 : R.sc'.τ * w231743.q ≤ 1 * w231743.q := mul_le_mul_of_nonneg_right hτ w190203
    linarith [w877104]
  have w906234 : (Fintype.card (Fin w231743.I) : ℝ) ≤ E.Z ^ 4 := by rw [Fintype.card_fin]; exact w094024.trans w019326
  have w860387 : (Fintype.card R.w558414 : ℝ) ≤ E.Z ^ 4 := w585466.trans w019326
  have w767865 : E.w874025 R.w558414 w231743.q ≤ E.Z ^ 4 := w488933.trans w019326
  have w521087 : E.w874025 (Fin w231743.I) R.q' ≤ E.Z ^ 4 := by
    show (Fintype.card (Fin w231743.I) : ℝ) * Fintype.card w231743.w.D * Real.log R.q' ≤ R.Z ^ 4
    rw [Fintype.card_fin, ← w883580.Field.v690086.w527593.w166329 w231743.w]
    have hl : Real.log R.q' ≤ 2 * w231743.x ^ 2 := (Real.log_le_log w492324 w402867).trans w231743.w141350
    have w308160 : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne R.q'))
    have hdx : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ w231743.x := by nlinarith
    have w986674 : 2 * w231743.x ^ 3 ≤ R.Z := by nlinarith
    calc (w231743.I : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * Real.log R.q' ≤ R.Z * w231743.x * (2 * w231743.x ^ 2) := by gcongr
      _ = R.Z * (2 * w231743.x ^ 3) := by ring
      _ ≤ R.Z * R.Z := mul_le_mul_of_nonneg_left w986674 (by linarith)
      _ ≤ R.Z ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ w081952 (by norm_num)
  have w077494 : w231743.q * E.Υ ≤ E.top := by
    have h1 : (w231743.q : ℝ) * E.Υ ≤ Real.exp (R.Z ^ 2) := (w928920 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) :=
      Real.exp_le_exp.2 ((pow_le_pow_right₀ w081952 (by norm_num)).trans (Nat.le_ceil _))
    have h3 : Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) ≤ (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by rw [w203611]; linarith [Real.exp_one_lt_d9]) _
    have h4 : ((w231743.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
      have ht : (E.top : ℝ) = (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
        show ((E.P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
        exact Nat.cast_pow _ _
      rw [ht]; push_cast; linarith
    exact_mod_cast h4
  have w760459 : E.w820842 4 R.w600635 w231743.w246276 w231743.q R.q' X w698149 :=
    ⟨w254087, w176121, w073787, w906234, w860387, w767865, w521087, w884212, w231721, w877104, w077494, (w928920 p).2.2.1⟩
  have w930558 : E.v886155 w231743.w246276 w231743.sc.n R.q' := w549915 p hPp
  have hnx : (w231743.sc.n : ℝ) ≤ 2 * w231743.x ^ 2 := by
    have h1 : R.q₀ ^ w231743.sc.n ≤ R.q' := by
      have := w930558.2.1
      rw [w203611] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) this
    have w860464 : ((R.q₀ ^ w231743.sc.n : ℕ) : ℝ) ≤ R.q' := by exact_mod_cast h1
    push_cast at w860464
    have h2 : (R.q₀ : ℝ) ^ w231743.sc.n ≤ w231743.q := w860464.trans w402867
    have w239942 : 1 ≤ Real.log R.q₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 100)).trans w334549)
    have h3 : (w231743.sc.n : ℝ) * Real.log R.q₀ ≤ Real.log w231743.q := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith only [w334549]) _) h2
    have h4 : (w231743.sc.n : ℝ) ≤ w231743.sc.n * Real.log R.q₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) w239942
    linarith only [h3, h4, w231743.w141350]
  have w249481 : (w231743.sc.n : ℝ) ≤ E.Z ^ 3 := by
    have h1 : 2 * w231743.x ^ 2 ≤ R.Z := by
      have w951793 : (2 : ℝ) ≤ w231743.x ^ 2 := by nlinarith only [w622675]
      calc 2 * w231743.x ^ 2 ≤ w231743.x ^ 2 * w231743.x ^ 2 := mul_le_mul_of_nonneg_right w951793 (sq_nonneg _)
        _ = w231743.x ^ 4 := by ring
        _ ≤ R.Z := w501123
    have w934531 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ w081952 (by norm_num)
    show (w231743.sc.n : ℝ) ≤ R.Z ^ 3
    linarith
  have hq' : R.q' = Q ^ R.r' * E.P ^ w231743.sc.n := by
    show Q ^ R.r' * R.q₀ ^ w231743.sc.n = Q ^ R.r' * E.P ^ w231743.sc.n
    rw [w203611]
  have hcop : (Q ^ R.r').Coprime E.P := by
    rw [w203611]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes R.w325845 R.w639599).2
      (by have := R.w423972; have := R.w101647; omega))
  have w346592 := hL E (w034648.mono w916902) R.w600635 w231743.w246276 w231743.q R.q' X w698149 w760459 f w858944 hdisj w231743.sc.n (Q ^ R.r')
    w730263 w249481 w930558 hq' hcop
  have w019127 : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.w229224 := le_trans w139572 w034648.1
  have hU : w369767 (fun o (k : R.w558414) => X k o) :=
    w063112.w812984 (E := fun o (k : R.w558414) => X k o) (E' := fun o (b : Fin w231743.I) => w698149 b o) w073787
  have w399732 : ∀ k, w369767 (X k) := fun k => (w834876.mp hU).1 k
  have w236722 : ∀ k, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 (E.v500975 (f k)) := fun k =>
    ⟨(w577631 k).1, (w577631 k).2.1, E.g, E.w654594, E.w989337, w541013.w481474.w680212 E (fun τ j => w858944 k τ j)⟩
  set w619415 : R.w558414 → w231743.w.W.M.F := fun k => R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k) with w003997
  set w281531 : R.w558414 → w231743.w.W.M.F := fun k => R.ℛ.w293067 (E.v500975 (f k)) w231743.q (X k) with hyc
  have w638293 : R.w654339 X = w381257 Finset.univ w619415 := rfl
  have w502324 : dist (R.w654339 X) (w381257 Finset.univ w281531) ^ 2 = ∑ k, dist (w619415 k) (w281531 k) ^ 2 := by
    rw [w638293]
    exact v476373.w527373 (w := w231743.w) hU w619415 w281531
      (fun k => R.ℛ.w252960 (X k) (w577631 k) w884212 (w399732 k)) (fun k => R.ℛ.w252960 (X k) (w236722 k) w884212 (w399732 k))
      (fun k => R.ℛ.fix (X k) (w577631 k) w884212 (w399732 k)) (fun k => R.ℛ.fix (X k) (w236722 k) w884212 (w399732 k))
  have hk : ∀ k, dist (w619415 k) (w281531 k) ^ 2 ≤
      w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.w999721 (by omega) (by omega) (w577631 k) (w236722 k) w884212 (w399732 k)
  have w465220 : ∀ b : Fin w231743.I, ∑ k : {k : R.w558414 // R.w600635 k = b},
      w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k.1)) (E.v500975 (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (w541013.w812916 (w332825 p b) w231743.w246276) ?_
    exact mul_le_mul_of_nonneg_left (hX1 p hPp) (by positivity)
  have w182475 : ∑ k, w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) ≤
      w231743.I * (Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.w600635 (fun k => w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)))]
    calc _ ≤ ∑ _b : Fin w231743.I, (Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => w465220 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w857782 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.w487912
  have w404670 : 0 < R.sc'.T := by linarith
  have w251178 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.w229224)⁻¹ := E.w654594.1.1.1
    have w795835 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.w229224 := pow_le_pow_right₀ w857782 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ w081952 w139572) w034648.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos w404670 8) w795835)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 w404670.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ w404670 (le_self_pow₀ w857782 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos w019127 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos w019127 2) (pow_le_pow_right₀ w081952 (by norm_num))
  have w893457 : (Fintype.card R.w558414 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.w558414 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul w585466 w251178 (mul_nonneg R.sc'.w126749.le (sq_nonneg _)) w019127.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ w019127.ne', one_mul]
  have w353514 : w231743.x ^ (-27 : ℝ) = (w231743.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have w251734 : (w231743.sc.n : ℝ) * (w231743.x ^ 27)⁻¹ ≤ 2 * (w231743.x ^ 25)⁻¹ := by
    have hx2 : w231743.x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have w429335 : (0 : ℝ) ≤ (w231743.x ^ 25)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le _)
    rw [show w231743.x ^ 27 = w231743.x ^ 25 * w231743.x ^ 2 by ring, mul_inv, ← mul_assoc]
    calc (w231743.sc.n : ℝ) * (w231743.x ^ 25)⁻¹ * (w231743.x ^ 2)⁻¹ ≤ 2 * w231743.x ^ 2 * (w231743.x ^ 25)⁻¹ * (w231743.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx w429335) (inv_nonneg.2 (sq_nonneg _))
      _ = 2 * (w231743.x ^ 25)⁻¹ * (w231743.x ^ 2 * (w231743.x ^ 2)⁻¹) := by ring
      _ = 2 * (w231743.x ^ 25)⁻¹ := by rw [mul_inv_cancel₀ hx2, mul_one]
  have hS2 : dist (R.w654339 X) (w381257 Finset.univ w281531) ^ 2 ≤
      16 * w231743.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (w231743.x ^ 25)⁻¹ + R.Z⁻¹ := by
    rw [w502324]
    have hs1 : ∑ k, dist (w619415 k) (w281531 k) ^ 2 ≤ ∑ k, w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) +
        Fintype.card R.w558414 * (R.sc'.e * R.sc'.T ^ 2) := by
      calc _ ≤ ∑ k, (w060503 w231743.w246276 (w342988 w231743.a₀ (R.S k)) (E.v500975 (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ w231743.I := Nat.cast_nonneg _
    have w579870 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have w137697 : (w231743.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * w231743.x ^ (-27 : ℝ))) ≤
        16 * w231743.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (w231743.x ^ 25)⁻¹ := by
      rw [w353514]
      have w376869 : (0 : ℝ) ≤ 8 * w231743.I * Fintype.card (L ≃ₐ[ℚ] L) := by positivity
      calc (w231743.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * w231743.sc.n * (8 * (w231743.x ^ 27)⁻¹)) =
            8 * w231743.I * Fintype.card (L ≃ₐ[ℚ] L) * ((w231743.sc.n : ℝ) * (w231743.x ^ 27)⁻¹) := by ring
        _ ≤ 8 * w231743.I * Fintype.card (L ≃ₐ[ℚ] L) * (2 * (w231743.x ^ 25)⁻¹) := mul_le_mul_of_nonneg_left w251734 w376869
        _ = _ := by ring
    linarith
  have w452262 : w530770 (w381257 Finset.univ w281531 ⊞₂ R.w350316 X w698149) (R.w367924 X w698149) ≤ R.w141361 + (R.Z ^ 1)⁻¹ := w346592
  have hlip : w530770 (R.w654339 X ⊞₂ R.w350316 X w698149) (R.w367924 X w698149) - w530770 (w381257 Finset.univ w281531 ⊞₂ R.w350316 X w698149) (R.w367924 X w698149) ≤
      w225675 (R.w367924 X w698149) * dist (R.w654339 X ⊞₂ R.w350316 X w698149) (w381257 Finset.univ w281531 ⊞₂ R.w350316 X w698149) := by
    rw [w903466.w044525 (R.w654339 X ⊞₂ R.w350316 X w698149), w903466.w044525 (w381257 Finset.univ w281531 ⊞₂ R.w350316 X w698149)]
    exact w903466.w000746 _ _ _
  have hdb : dist (R.w654339 X ⊞₂ R.w350316 X w698149) (w381257 Finset.univ w281531 ⊞₂ R.w350316 X w698149) ≤
      dist (R.w654339 X) (w381257 Finset.univ w281531) := by
    have h := w903466.w933315 (R.w654339 X) (R.w350316 X w698149) (w381257 Finset.univ w281531) (R.w350316 X w698149)
    rwa [dist_self, add_zero] at h
  have w595136 : 0 ≤ w225675 (R.w367924 X w698149) := dist_nonneg
  have hfin := w351531.v524025 w117650 w110546 (by exact_mod_cast R.I_pos) w859824 w632604 w595136 dist_nonneg hS2
  have w222497 : (R.Z ^ 1)⁻¹ ≤ R.Z⁻¹ := by rw [pow_one]
  have w004267 : w231743.x ^ (-9 : ℝ) = (w231743.x ^ 9)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hdb w595136
  rw [w004267]
  linarith

end w920300
