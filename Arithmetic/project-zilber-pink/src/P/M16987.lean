import P.M17614

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w399838.v999912.w732326
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a R : ℕ} {z : V a}

def v458770 (z : V a) : ℝ := ∑ j, ((z j).im + 1)
def w860522 (R : ℕ) (z : V a) : ℝ := Real.exp (2 * π * R * ∑ j, (z j).im)
theorem w632367 : 0 < w860522 R z := Real.exp_pos _
theorem w806156 (c : z ∈ U a) : 0 ≤ v458770 z := sum_nonneg fun j _ => by linarith [c j]
theorem w528904 (b : w524132 R) (h : a ≤ R) {X : ℕ} (x : 3 ^ (8 * R ^ 2) ≤ X) (c : z ∈ U a) :
    Real.exp (R * v458770 z) * Real.exp (2 * v458770 z) * Real.exp (2 * v458770 z) ≤ X * w860522 R z := by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have r' : (a : ℝ) ≤ R := by exact_mod_cast h
  have e : ∑ j, (z j).im = v458770 z - a := by simp [v458770, sum_add_distrib]
  have y : Real.exp ((8 * R ^ 2 : ℕ) * 1) ≤ X := by
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by exact_mod_cast x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y w632367.le)
  rw [w860522, e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have p1 : π * (R * a) ≤ 4 * (R * R) := by gcongr; exact Real.pi_le_four
  have s := w806156 c
  have p2 : 3 * (R * v458770 z) ≤ π * (R * v458770 z) := by gcongr; exact Real.pi_gt_three.le
  push_cast
  nlinarith
theorem w556905 : ‖∏ j, (w221971 z j)⁻¹ ^ R‖ = w860522 R z := by
  simp only [norm_prod, norm_pow, w221971, ← Complex.exp_neg, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, w860522, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by simp; ring
theorem w647201 : (∏ j, w221971 z j ^ R) * ∏ j, (w221971 z j)⁻¹ ^ R = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => by rw [← mul_pow, w221971, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
theorem w687244 (j : Fin a) : w221971 (z + Pi.single j 1) = w221971 z := funext fun l => by
  rw [w221971, w221971, Pi.add_apply, mul_add, Complex.exp_add, Pi.single_apply]; split_ifs <;> simp
theorem w837989 {n : ℕ} {Θ : V a → w892880 n} {N : Fin a → w892880 n} (h1 : ∀ z w, Θ (z + w) = Θ z * Θ w) (h2 : ∀ j ξ, Θ (Pi.single j ξ) = w213904 (N j) ξ)
    (k i : Fin n) (z : V a) (j : Fin a) : ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ v276258 (Θ · i k) z j = u.eval := by
  refine ⟨.C (Θ (update z j 0) i k) + .C ((N j * Θ (update z j 0)) i k) * .X + .C (2⁻¹ * (N j * N j * Θ (update z j 0)) i k) * (.X * (.X - 1)),
    Nat.lt_succ_of_le (by compute_degree), funext fun ξ => ?_⟩
  have : Θ (update z j ξ) = w213904 (N j) ξ * Θ (update z j 0) := by rw [← h2, ← h1, add_comm, ← w759210, zero_add]
  simp only [v276258, this, w213904, add_mul, one_mul, smul_mul_assoc]
  simp; ring
theorem w987732 : wt (2 * R) ∅ z = w860522 R z * w860522 R z := by rw [w860522, ← Real.exp_add, wt, compl_empty]; congr 1; push_cast; ring
theorem w141584 {u v : ℂ} {δ : ℝ} (h : ‖(∏ j, w221971 z j ^ R) * u - v‖ ≤ δ) : ‖v * ∏ j, (w221971 z j)⁻¹ ^ R - u‖ ≤ δ * w860522 R z := by
  rw [← w556905, ← one_mul u, ← w647201 (R := R) (z := z), mul_right_comm, ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
theorem small {n X L κ : ℕ} (n1 : 0 < n) (x0 : n ≤ X) (x : 2 ≤ X) (x1 : κ ≤ X) (w023185 : X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L) :
    (κ : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) ≤ 1 / (2 * n) ∧ (1 : ℝ) / (2 * n) ≤ A 1 R := by
  have w253539 : (2 : ℝ) ≤ X := by exact_mod_cast x
  have w501625 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have w822701 : (X : ℝ) ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L := by exact_mod_cast w023185
  refine ⟨?_, ((div_le_one (by positivity)).2 (by linarith)).trans (Nat.one_le_cast.2 (ack_pos 6 R))⟩
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (X : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) * (X * X) := by gcongr
    _ = X ^ (a + 13) * (9 * (L + 1)) ^ a / 2 ^ L := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 w822701

theorem w375114 (one : w018890) (w628094 : w394847) : w675701 := by
  intro R a n q m f G G' T b M w408590 w419095 co
  obtain ⟨p, dp, w613781, w215611⟩ := one 3 (2 * R)
  obtain ⟨ha, hn, hq⟩ := M.dim
  obtain ⟨X, L, x0, x1, w838305, w862646, w023185, w330657⟩ := v952775 b ha
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have w162929 : (R : ℝ) ≤ X := by exact_mod_cast x0
  obtain ⟨Θ, h1, h2, -, h4, h5, w911673⟩ := v384309 b hn (N := fun j => T j - 1) (fun j => ⟨(M.w317477 j).1, fun l =>
    (((M.w317477 j).2.1 l).sub_right (.one_right _)).sub_left (.one_left _), fun i k => (norm_sub_le _ _).trans (by
      linarith [(M.w317477 j).2.2 i k, w136660 i k])⟩) univ
  simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at h2 w911673
  have hT : ∀ j, Θ (Pi.single j 1) = T j := fun j => by simp [h2, w213904]
  have hp : ∀ z j, Θ (z + Pi.single j 1) = T j * Θ z := fun z j => by rw [add_comm, h1, hT]
  have tb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → ∀ w, (∀ j, ‖w j‖ = ‖z j‖) → w488775 (X * Real.exp (2 * v458770 z)) (Θ w) := fun z c y w e =>
    (w911673 w (fun j => (z j).im + 1) fun j => ⟨by linarith [c j], (e j).trans_le ((norm_le_abs_re_add_abs_im _).trans (by
      linarith [y j, (abs_le.2 ⟨by linarith [c j], by linarith⟩ : |(z j).im| ≤ (z j).im + 2)]))⟩).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast w838305) (Real.exp_pos _).le)
  have s1 : ∀ z ∈ U a, 1 ≤ Real.exp (2 * v458770 z) := fun z c => Real.one_le_exp (by linarith [w806156 c])
  have mp : ∀ z ∈ U a, ∀ j, G' (z + Pi.single j 1) * Θ (z + Pi.single j 1) = G' z * Θ z := fun z c j => by
    rw [hp, ← Matrix.mul_assoc, ((M.w443008 z c).2 j).2]
  have w337210 : ∀ {w : V a}, (∀ j, |(w j).re| ≤ 1) → ∀ j, |(w j).re| ≤ 5 := fun y j => (y j).trans (by norm_num)
  have w841755 : ∀ z ∈ U a, w488775 (X ^ 4 * w860522 R z) (G' z * Θ z) := fun z c => by
    obtain ⟨w, u, e, y, t⟩ := v040221 (H := fun z => G' z * Θ z) mp c
    rw [← show G' w * Θ w = G' z * Θ z from t, show w860522 R z = w860522 R w by simp only [w860522, e]]
    refine (w488775.mul (c := R * Real.exp (R * v458770 w)) (fun k i => (M.w779923 w u y i k).2) (tb w u (w337210 y) w fun _ => rfl) hn (by positivity) (by positivity)).mono ?_
    calc _ = R * R * X * (Real.exp (R * v458770 w) * Real.exp (2 * v458770 w) * 1) := by ring
      _ ≤ X * X * X * (Real.exp (R * v458770 w) * Real.exp (2 * v458770 w) * Real.exp (2 * v458770 w)) := by gcongr; exact s1 w u
      _ ≤ X * X * X * (X * w860522 R w) := mul_le_mul_of_nonneg_left (w528904 b ha w862646 u) (by positivity)
      _ = _ := by ring
  have gb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → w488775 (X ^ 6 * w860522 R z) (G z) := fun z c v => by
    obtain ⟨w, u, e, y, t⟩ := v040221 (H := fun z => Θ (-z) * G z) (fun z c j => by
      rw [((M.w443008 z c).2 j).1, ← Matrix.mul_assoc, ← hT, ← h1, neg_add, neg_add_cancel_right]) c
    have e' : v458770 w = v458770 z := by simp only [v458770, e]
    rw [show G z = Θ z * (Θ (-w) * G w) by rw [show Θ (-w) * G w = Θ (-z) * G z from t, ← Matrix.mul_assoc, ← h1, add_neg_cancel, h5, Matrix.one_mul]]
    refine ((tb z c v z fun _ => rfl).mul ((tb w u (w337210 y) (-w) fun _ => norm_neg _).mul (c' := R * Real.exp (R * v458770 w)) (fun i k => (M.w779923 w u y i k).1) hn
      (by positivity) (by positivity)) hn (by positivity) (by positivity)).mono ?_
    rw [e']
    calc _ = R * R * R * X ^ 2 * (Real.exp (R * v458770 z) * Real.exp (2 * v458770 z) * Real.exp (2 * v458770 z)) := by ring
      _ ≤ X * X * X * X ^ 2 * (X * w860522 R z) := mul_le_mul (by gcongr) (w528904 b ha w862646 c) (by positivity) (by   positivity)
      _ = _ := by ring
  have xa : ∀ z ∈ U a, AnalyticAt ℂ (fun z => ∏ j, w221971 z j ^ R) z := (v921748.v227210 univ fun j _ => (co j).2.1.pow R).w464246 w113056 w408590.1
  choose P w237790 w188036 using fun (t : Fin q) (k : Fin n) => w628094 a L (fun z => (∏ j, w221971 z j ^ R) * (G' z * Θ z) t k) (X ^ 4)
    (fun z c => (xa z c).mul (w939683 (fun k i => (M.w464246 i k).2 z c) (h4 z) t k)) fun z c => ⟨by
      refine le_of_mul_le_mul_right ?_ (w632367 (R := R) (z := z))
      rw [norm_mul, mul_right_comm]
      nth_rw 1 [← w556905]
      rw [← norm_mul, w647201, norm_one, one_mul]; exact w841755 z c t k, fun j => by simp only [w687244, mp z c]⟩
  obtain ⟨B, hB, w912200⟩ : ∃ B : V a → w290106 q n, (∀ z t k, B z t k = MvPolynomial.eval (w221971 z) (P t k) * ∏ j, (w221971 z j)⁻¹ ^ R) ∧
      ∀ z j, B (z + Pi.single j 1) = B z := ⟨fun z => .of fun t k => MvPolynomial.eval (w221971 z) (P t k) * ∏ j, (w221971 z j)⁻¹ ^ R, fun _ _ _ => rfl, fun z j => by simp only [w687244]⟩
  have pB : ∀ t k, v921748 (a * L * R + a * (R * R)) (U a) f (B · t k) := fun t k =>
    ((v921748.w130823 (w237790 t k) fun j => (co j).2.1).mul ((v921748.v227210 univ fun j _ => (co j).2.2.pow R).mono (by simp))).congr fun z _ => hB z t k
  have ga := fun i k => (M.w464246 i k).1
  have w902116 : ∀ k, v893965 f G (a * L * R + a * (R * R)) fun i z => (G z * B z) i k := fun k => ⟨_, fun t => pB t k, fun _ _ _ => Matrix.mul_apply⟩
  have wp : ∀ j, ∀ z ∈ U a, G (z + Pi.single j 1) * B (z + Pi.single j 1) - Θ (z + Pi.single j 1) = T j * (G z * B z - Θ z) := fun j z c => by
    rw [w912200, hp, ((M.w443008 z c).2 j).1, Matrix.mul_assoc, Matrix.mul_sub]
  have i0 : ∀ k i, v601406 (2 * R) ∅ (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) fun z => (G z * B z) i k - Θ z i k := fun k i => by
    refine ⟨fun z c => ((w902116 k).w464246 ga w408590 i z c).sub (h4 z i k), fun j _ z c ξ x => (w646920 (W := fun z => G z * B z - Θ z) (wp j) c i k 3 x).trans
      (by rw [(M.w317477 j).1, zero_mul]; rfl), fun z c => ?_, fun j x => absurd x (notMem_empty j)⟩
    have u := w053033 c
    have y := w632367 (R := R) (z := z)
    have := (gb z u fun j => (c j).1.2).mul (M' := B z - G' z * Θ z) (c' := (9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L * w860522 R z) (fun t k => by
      rw [Matrix.sub_apply, hB]; exact w141584 (w188036 t k z fun j => (c j).1.1)) hq (by positivity) (by positivity) i k
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (M.w443008 z u).1, Matrix.one_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_right w162929 (by positivity)).trans_eq ?_)
    rw [w987732]; ring
  choose v w991681 w136914 using fun k => v044035 ga w408590 w419095 (κ := w731930 3 (3 + 2 * R + 9)) (fun g B w223984 y2 w501625 => w215611 g B w223984 y2 fun z x y => w501625 z x (y.trans (by norm_num)))
    dp w613781 (fun j => (co j).1) (w902116 k) (w837989 h1 h2 k) (i0 k) univ
  choose A w191004 eA using w991681
  rw [card_univ, Fintype.card_fin] at w191004 w136914
  refine ⟨fun z => .of fun t k => A k t z, fun t k => (w191004 k t).mono w330657, fun z c i k => ?_⟩
  obtain ⟨w456038, w475049⟩ := ((w136914 k i).congr (e' := fun z => (G z * (Matrix.of fun t k => A k t z) : w892880 n) i k - (1 : w892880 n) i k) fun z c => by
    simp only [piecewise_univ, h5, eA k i z c, Matrix.mul_apply, Matrix.of_apply]).fin c
  obtain ⟨w, w'⟩ := small (R := R) i.pos (hn.trans x0) (le_trans (by norm_num) (le_trans b x0)) x1 w023185
  refine ⟨w456038.trans w, fun j => le_trans (le_of_eq ?_) ((w475049 j).trans (mul_le_mul_of_nonneg_right (w.trans w') (Real.exp_pos _).le))⟩
  rw [w665140, fderiv_sub_const]

end w399838.v999912.w732326
