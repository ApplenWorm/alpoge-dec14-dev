import P.M78830
import P.M71112
import P.M46933
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130


private theorem w412451 {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤ Real.exp (a +
    1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem w261932 {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section w262670
variable {F : Type} [Field F] [NumberField F]

private theorem w136637 {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : v896959.w168457 x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

omit [NumberField F] in
private theorem w173307 (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

omit [NumberField F] in
private theorem w410197 (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem w112977 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ w715702 B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

omit [NumberField F] in
private theorem w172436 {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H :
    ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

omit [NumberField F] in
private theorem w080332 {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞
    F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine w172436 w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

omit [NumberField F] in
private theorem w485427 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (w577833 B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold w577833
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem w329329 {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (w644785 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, w799076⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← w799076]
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have hN : 0 < N := Fin.pos j
  have w751008 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := w799076 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have w557112 : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, w799076]
    exact w172436 v M (w644785 v)
  have hlh : v896959.w168457 M.det ≤ Real.log P := w136637 (Real.log_nonneg hP1) w557112
  have w800715 := (w476106 d F hd M.det).2 hM w
  have w090100 : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have w173551 : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log w090100, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * v896959.w168457 M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have w759487 : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have w974735 : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← w173307, w759487]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [w173307, w799076]
          exact mul_le_mul (w080332 w M hH (w644785 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← w799076]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right w173551 (apply_nonneg _ _)).trans w974735
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log w751008]
      ring

omit [NumberField F] in
private theorem w533223 (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

omit [NumberField F] in
private theorem w239494 {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ, (s ρ :
    F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end w262670

set_option maxHeartbeats 1000000 in
theorem w656851 (hC : w418536) : w198262 w465163 := by
  intro N q d t u hN F _ _ hd B hB w254510 y _hy c J hc1 w009678 hL w513829
  classical
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w751008 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have w128625 : (0 : ℝ) < N := by linarith
  have w119855 : 1 ≤ w715702 B := le_max_left _ _
  have w152520 : 0 < w715702 B := lt_of_lt_of_le one_pos w119855
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w727569 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have w700731 : 0 ≤ Real.log (w715702 B) := Real.log_nonneg w119855
  have w502788 : w758976 B = 1 + Real.log |(discr F : ℝ)| + Real.log (w715702 B) := rfl
  have w420040 : 1 ≤ w758976 B := by linarith
  have w472424 : w730594 F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [w730594, w087953]
  have w184345 : w730594 F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * w758976 B := by
    rw [w472424]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w094879 : 0 ≤ w730594 F d := by rw [w472424]; positivity
  obtain ⟨P, w799076⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * w715702 B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := w799076 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ w119855)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have w793719 : (N : ℝ) ≤ N * w758976 B := le_mul_of_one_le_right w128625.le w420040
  have w412769 : (d : ℝ) ≤ d * w758976 B := le_mul_of_one_le_right (by linarith) w420040
  have w069785 : Real.log N ≤ N * w758976 B := by
    have := Real.log_le_sub_one_of_pos w128625
    linarith
  have w816214 : Real.log (w715702 B) ≤ w758976 B := by linarith
  have pd : Real.log d ≤ d * w758976 B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have w011886 : Real.log P ≤ ((N : ℝ) ^ 2 + N) * w758976 B := by
    have w704251 : P ≤ ((N : ℝ) * w715702 B) ^ N := by
      rw [w799076, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (pow_nonneg
          w152520.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (w715702 B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * w715702 B) ^ N) := Real.log_le_log hP0 w704251
        _ = N * (Real.log N + Real.log (w715702 B)) := by
          rw [Real.log_pow, Real.log_mul w128625.ne' w152520.ne']
    have h2 : Real.log N + Real.log (w715702 B) ≤ N * w758976 B + w758976 B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (w715702 B)) := h1
      _ ≤ N * (N * w758976 B + w758976 B) := mul_le_mul_of_nonneg_left h2 w128625.le
      _ = ((N : ℝ) ^ 2 + N) * w758976 B := by ring
  have w569273 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have w248166 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have w835975 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, w850221⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have w597482 : 0 ≤ Y := by rw [w850221]; positivity
  have w864074 : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * w758976 B := by
    have := mul_le_mul_of_nonneg_left w011886 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [w850221]
    linarith
  obtain ⟨Z, w508491⟩ : ∃ Z : ℝ, Z = (w326709 N d : ℝ) * w758976 B := ⟨_, rfl⟩
  have hsum : w730594 F d + Y + Real.log N + Real.log (w715702 B) + Real.log d + 2 ≤ Z := by
    have hW : (w326709 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 + ((d : ℝ) +
        1) * N +
        2 * N + d + 3 := by simp [w326709]
    rw [w508491, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (w851471 N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ w851471 N q d t := by
      unfold w851471
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have w988594 : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (w465163 N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (w326709 N d : ℝ) := by
      simp [w465163, he]
    rw [hc] at w513829
    rw [w508491]
    linarith
  have w696257 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg w128625.le (by linarith)) (by linarith)
  have w112515 : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have w449987 : 0 ≤ (N : ℝ) * Z := mul_nonneg w128625.le (by linarith)
  have w070660 : 8 * (N : ℝ) * Z ≤ J := by linarith
  have w577558 : 2 * e * Z ≤ J := by linarith
  have w031802 : Z ≤ J := by linarith
  have w632629 : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have w522544 : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have w206503 : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (w852908 N q t : ℝ) with hl
  set s : ℝ := (w786239 N q : ℝ) with hs
  set A : ℝ := (w493496 N q d t : ℝ) with hA
  have w459112 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, w493496]
  have w308160 : 0 ≤ l := Nat.cast_nonneg _
  have w039297 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (w786239 N q : ℝ) := by
      unfold w786239; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (w051587 N q), Nat.cast_nonneg (α := ℝ) (w530183 N q)]
    linarith
  have hg : ∀ w, w046541 q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have w886785 : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have w228254 : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => w009678 w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have w134060 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have w442217 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have w379773 : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) := mul_le_mul_of_nonneg_right hN2 (by
      linarith)
  have w160814 : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 w308160
  have w274892 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left w039297 w442217
    linarith
  have w364403 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg w442217 w308160
  have w514725 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have w679712 : 0 ≤ (N : ℝ) * s := mul_nonneg w128625.le (by linarith)
  have hA1 : 1 ≤ A := by rw [w459112]; linarith
  have w979360 : ∀ w, 1 ≤ A - w046541 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (w886785 w) w308160
    rw [hg, w459112]
    linarith
  have G2 : ∀ w, 1 ≤ A + w046541 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (w228254 w) w308160
    rw [hg, w459112]
    linarith
  have w792351 : ∀ w v, w046541 q t (c w) - w046541 q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (w886785 w) w308160
    have h2 := mul_le_mul_of_nonneg_left (w228254 v) w308160
    rw [hg, hg, w459112]
    linarith
  have w172155 : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := w009678 w i
    rw [w459112]
    linarith
  have w683168 : ∀ w, J ≤ (A - w046541 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (w979360 w)) w632629
    linarith
  have w613995 : ∀ w, J ≤ (A + w046541 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) w632629
    linarith
  have w865733 : ∀ w v, (w046541 q t (c w) - w046541 q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (w792351 w v) w632629
  have w505047 : ∀ w i, 2 * J ≤ (2 * A + c w i) * J := fun w i => mul_le_mul_of_nonneg_right (w172155 w
      i) w632629
  have w662867 : J ≤ A * J := le_mul_of_one_le_left w632629 hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, w425588⟩ := hC d F hd (fun w => Real.exp ((A - w046541 q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - w046541 q t (c v)) * J)| ≤
      Real.exp (w730594 F d) := fun v => w425588 v
  have w168476 : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (w730594 F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose w077609 w168476 using w168476
  obtain ⟨ε, w262948⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then w077609 ρ else 0 :=
    ⟨_, rfl⟩
  have w215529 : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [w262948]; simp only [if_neg h]
  have w316566 : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤ Real.exp (w730594 F
      d) := fun v => by
    have h := w168476 (num v) v
    rw [if_pos rfl] at h
    rw [w262948]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (w730594 F
      d) := fun ρ v h => by
    rw [w262948]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := w168476 ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have w758548 : w730594 F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have w449785 : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (w316566 v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (w730594 F d)).trans
      (w412451 (by linarith))
  have w331012 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (w316566 v)).2
    exact (w261932 (b := w730594 F d) (by linarith)).trans (by linarith)
  have w657640 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact w449785 v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have w936791 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - w046541 q t (c v)) * J +
      1) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - w046541 q t (c v)) * J) + Real.exp (w730594 F d)).trans
      (w412451 (by linarith [w683168 v]))
  have w881063 : ∀ v : InfinitePlace F, Real.exp ((A - w046541 q t (c v)) * J - 1) ≤ v (θ :
      F) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (w261932 (b := w730594 F d) (by linarith [w683168 v])).trans (by linarith)
  have w689696 : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ w715702 B :=
    fun v f i j => (w541291 _ v).trans (w112977 B f i j)
  have w908846 : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) = w577833 B f i (fun j => ((y b j : 𝓞 F)
      : F)) := by
    intro f i b
    simp only [w577833, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := w329329 hd v (B (w254510 v)) (hB (w254510 v)) w119855 (fun v' => w689696 v' (w254510 v)) (y b)
      (R := J) (fun i => by
        rw [w908846]
        have := mul_le_mul_of_nonneg_right (hc1 v i) w632629
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← w799076] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [w850221]; linarith))
  have w822090 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤ Real.exp (2 * A * J + 1 +
      Real.log d) := fun v => by
    rw [w239494]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ w606069 : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => w657640 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add (2 *
            A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have w061445 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) :
      F) := fun v => by
    rw [w239494, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have w220781 : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤ Real.exp (w730594 F d + Real.log
        d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ w606069 ∈ Finset.univ.erase (num v), Real.exp (w730594 F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (w730594 F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (w730594 F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := w410197 v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := w261932 (a := 2 * A * J - 1) (b := w730594 F d + Real.log d) (by
        linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [w331012 v]

  have w536362 : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ w851471 N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ w851471 N q d t * v (θ : F) := fun v => w533223 v _ _ _
  have w411312 : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ w851471 N q d t * θ : 𝓞 F) :
      F) := fun v => by
    rw [w536362]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (w061445 v)) _)
      ((Real.exp_pos _).trans_le (w881063 v))
  refine ⟨num, ε, θ, ⟨num.injective, w215529, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine w136637 (mul_nonneg (by positivity) w632629) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine w136637 (mul_nonneg (by linarith) w632629) fun v => (w657640 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine w136637 (mul_nonneg (by linarith) w632629) fun v => (w936791 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [w613995 v])
  ·
    intro w i b
    refine w136637 (mul_nonneg (by linarith [w172155 w i]) w632629) fun v => ?_
    rw [w173307, w908846]
    by_cases w573381 : v = w
    · subst w573381
      calc v (ε (num v) : F) * v (w577833 B (w254510 v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (w449785 v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have w713276 : num v ≠ num w := fun h => w573381 (num.injective h)
      calc v (ε (num w) : F) * v (w577833 B (w254510 w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (w730594 F d) * ((N : ℝ) * w715702 B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v w713276)
              (w485427 B (w254510 w) i v (y b) w152520.le (fun j => w689696 v _ i j) (fun j => hyv v b
                  j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (w730594 F d + Real.log N + Real.log (w715702 B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log w128625, Real.exp_log w152520]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [w505047 w i])
  ·
    intro w
    refine w136637 (mul_nonneg (by linarith [w979360 w]) w632629) fun v => ?_
    rw [w173307]
    by_cases w573381 : v = w
    · subst w573381
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - w046541 q t (c v)) * J + 1) :=
            mul_le_mul (w449785 v) (w936791 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have w713276 : num v ≠ num w := fun h => w573381 (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (w730594 F d) * Real.exp ((A - w046541 q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v w713276) (w936791 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [w865733 w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have w237174 : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have w714531 : e * (1 + Real.log d) ≤ e * Z := mul_le_mul_of_nonneg_left (by linarith) (by
        linarith)
    refine w136637 (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by
        linarith))
      w632629) fun v => ?_
    rw [w536362]
    have w258792 : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (w936791 v).trans (Real.exp_le_exp.mpr (by linarith [w613995 v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ w851471 N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ w851471 N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (w822090 v) _) w258792 (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := w411312 v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ w851471 N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ w851471 N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have w165435 : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - w046541 q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ w851471 N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (w061445 v)
      have w965683 := (Real.exp_pos _).trans_le (w881063 v)
      rw [w536362, Real.log_mul (pow_pos hs0 _).ne' w965683.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (w061445 v)
      have h2 : (A - w046541 q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le w965683).mpr (w881063 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have w098827 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - w046541 q t (c
        v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have w757178 : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have w213934 : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left w757178 (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (w411312 v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - w046541 q t (c v))
           * J - 1)) := by
          rw [hsplit, w098827]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w165435 v) (Nat.cast_nonneg _)

theorem w090817 : w198262 w465163 :=
  w656851 w480650

end w403962.w560503
