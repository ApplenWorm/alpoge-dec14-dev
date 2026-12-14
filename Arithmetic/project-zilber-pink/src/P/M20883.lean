import P.M44978
import P.M93955
import P.M40387
import P.M86483

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.H
open Matrix Complex Filter Topology
open W (w225675 w093127 w039537 w921278 w739545 w409063)
open w964983 (v376252 w595371 v930430 w731612 w379299 w488775 w854751)
open N (v298013 w165337)
open N.w019269 (w508730 w863079 w356276 w402188)
open w964983.Y (w007744 v554185 w754151 w911380 w354353 w038680 w241474 w043041 w697322 w341187 w766587 w868153)
open w964983.P (w733844 w611667 w350410)
open U
open scoped N.w931005
open Metric
open w964983 (w135607)
open w964983.P (w902096 w893910)
open v783488 (w122178)
open W (v592540 v426578)
variable {D : w063846} {M k w : ℕ} {f g : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ}

theorem w288997 {δ : ℝ} (h : 0 < δ) (m : ℕ) : ∃ C, ∀ σ : ℝ, 0 ≤ σ → Real.exp (-(δ * σ)) * (1 + σ) ^ m ≤ C :=
  ⟨m.factorial * Real.exp δ / δ ^ m, fun σ z => by
    have := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (δ * (1 + σ)) (by positivity) m)
    rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_left_comm,
      ← Real.exp_add, mul_comm (1 + σ), show δ * σ + δ = δ * (1 + σ) by ring]
    exact this⟩
theorem w402969 (M0 : 0 < M) (h : D.w387038 M k f) (u : w854751 D k f) (a : D.w498032) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, w512593, O, w968591, o', -, H⟩ := w541791 D M a a.K M0 a.w115587.1 a.w115587.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  obtain ⟨w223361, w747348, w583709⟩ := w964983.Y.w660439 (isOpen_ball.prod w968591) a1 (fun p m j e => a3 u p m ⟨j, e⟩) Finset.univ
  have δ0 : 0 < Real.pi / M := by positivity
  have w582664 := Set.prod_mono (closedBall_subset_ball (x := (0 : Fin a.m → ℂ))
    (Real.one_lt_exp_iff.2 (show 0 < Real.pi * η / M by positivity))) o'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.w115587.1.image_of_continuousOn (((v157470 D).1 _ w350410).1.mono a.w115587.2))
    ).exists_bound_of_continuousOn (w747348.continuousOn.mono w582664)
  obtain ⟨B, b, w858269, hB⟩ := w964983.Y.w354482 a v990159
  obtain ⟨E, hE⟩ := w288997 δ0 (b * k)
  refine ⟨|C| * B ^ k * E, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have q : ∀ j, ‖w810138.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi / M * t j)) := fun j => by rw [w964983.Y.w650644 M0, I_mul_im, ofReal_re]
  have m : ((fun j => w810138.ex (I * t j / (2 * M))), D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (q j).trans_le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg δ0.le (t0 j))))), x, hx, rfl⟩
  have s0 : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun j _ => t0 j
  have n : ‖fun j => I * t j‖ ≤ ∑ j, t j := (pi_norm_le_iff_of_nonneg s0).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (t0 j)]
    exact Finset.single_le_sum (fun j _ => t0 j) (Finset.mem_univ j)
  have w570428 := (hB _ x (a.w115587.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right n 1) b) w858269)
  rw [← a2 x (a.w115587.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => by rw [I_mul_im, ofReal_re]; linarith [t0 j]) tr, w583709 _ (w582664 m), norm_mul,
    norm_mul, norm_pow, norm_prod]
  simp only [q]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ((hC _ m).trans (le_abs_self C)) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) w570428 k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (hE _ s0) (by positivity)))
  rw [mul_pow, ← pow_mul]
  ring
theorem w541395 (w321856 : w964983.v715206.w546966) (M0 : 0 < M) (d : 3 ∣ M) (h : D.w387038 M k f) (u : w854751 D k f) : w488775 D k f := by
  obtain ⟨𝒞, f1, f2, -⟩ := w321856 D M M0 d
  choose C hC using w402969 M0 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C' ^ 2, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← w803044, ← w509580 h i m]
  exact pow_le_pow_left₀ w923726 ((w847700 (w893910 (w206181 i) m)).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))) 2
theorem w193957 (c : w122178 D) (h : D.w750543 f) (hy : y ∈ D.X) (v : Fin c.N → ℂ) :
    v592540 D (c.B *ᵥ v) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) v := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (w413876 c h m).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • v) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← v783488.w309628.w929001 c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
theorem w846315 (w457948 : v783488.v824674) (w321856 : w964983.v715206.w546966) (c : w122178 D) (M0 : 0 < M) (d : 3 ∣ M) {N : ℕ} (e : N = c.N) {β : Fin N → w295602 D.n ℂ}
    (hβ : ∀ i, D.pm D.y₀ *ᵥ β i = β i) {s : Fin (N + 1) → w295602 D.n ℝ → ℂ} (h : ∀ i, D.w387038 M k (s i))
    (hg : ∀ y, g y = (of fun j => (Fin.cons (s j y) fun i => v592540 D (β i) (s j) y : Fin (N + 1) → ℂ)).det) :
    D.w387038 M (k * (N + 1) + 1) g ∧ w488775 D (k * (N + 1) + 1) g := by
  subst e
  choose v w573381 using fun i => v783488.w505966.v814383 c v926915 v276023 (β i)
  have F : D.w387038 M ((c.N + 1) * k + 1) (w464435 c s) := v783488.w505966.w325679 v926915 v276023 w457948 D c M k s h
  obtain ⟨C, b⟩ := w541395 w321856 M0 d F (w144888 c M0 h)
  have e : ∀ y ∈ D.X, g y = w464435 c s y * (of v)ᵀ.det := fun y m => by
    rw [hg, w464435, v783488.w505966.w276288 (s := 1) (μ := 0) (x := fun i => s i y) (l := fun i => (fderiv ℂ (fun v => s i (c.pt v)) (c.cd y)).comp
      (LinearMap.toContinuousLinearMap (of v)ᵀ.mulVecLin)) (fun i => (one_mul _).symm) fun i u => by
        rw [one_mul, Pi.zero_apply, mul_zero, add_zero]; rfl, one_pow, one_mul]
    refine congrArg det (congrArg of (funext fun j => congrArg _ (funext fun i => ?_)))
    rw [← hβ, ← w573381, w193957 c (h j).1.1 m]
    exact congrArg _ (mulVec_single_one (of v)ᵀ i).symm
  rw [mul_comm k]
  exact ⟨⟨w964983.P.w887782 (f := (of v)ᵀ.det • w464435 c s) ((w902096 D).smul_mem F.1 _) fun y m => (e y m).trans (mul_comm _ _),
    fun γ i y m => by rw [e _ (w893910 (w206181 i) m), e y m, F.2 γ i y m, mul_assoc]⟩, C * ‖(of v)ᵀ.det‖ ^ 2, fun y m => by
      rw [e y m, norm_mul, mul_pow, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (b y m) (sq_nonneg _)⟩
theorem w278090 (nm : w181703) (a : D.w498032) (S : ℝ) : ∃ R, ∀ t : w295602 a.m ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ a.K, ∀ y, w165337 D (G a t I) x y →
    v376252 D y * ‖D.w825404 (G a t I) x‖ ^ 2 ≤ S → ‖y‖ ≤ R := by
  obtain ⟨c, c0, nm⟩ := nm D.n
  obtain ⟨C, e, b, -⟩ := (v990159 D).2.2.2.2
  obtain ⟨R, hR⟩ := a.w115587.1.isBounded.exists_norm_le
  obtain ⟨μ, w310890, hμ⟩ := N.w303720.w569409 D a.K a.w115587.2 a.w115587.1
  refine ⟨R + √(|C| * (1 + R) ^ e * S * c / μ), fun t t0 x m y tr s => ?_⟩
  have hx := a.w115587.2 m
  have r := hR x m
  have w575353 := (norm_nonneg x).trans r
  obtain ⟨n1, w570428, -⟩ := nm D le_rfl y tr.1 x hx
  have w450000 : 1 ≤ |C| * (1 + R) ^ e * v376252 D x := (b x hx).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg C)) (w820551 hx).le)
  have w456038 := w287314 hx (w816584 hx t0) (t := 2 * I.im) zero_le_one (by simp)
  have w475049 := w256488 hx tr
  rw [ofReal_one, mul_one] at w456038
  rw [w915672 hx tr] at s
  have p0 := (norm_pos_iff.2 (w061174 hx tr)).trans_le w456038
  have w303567 : v376252 D x ≤ S * w687699 D y x := (le_of_mul_le_mul_right (w475049.ge.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) w456038 2) n1.le).trans_eq (by ring))) p0).trans (mul_le_mul_of_nonneg_right s n1.le)
  have d := hμ x m (y - x)
  have c1 : (0 : ℝ) < c := by positivity
  have d0 : 0 ≤ v974390 D x y / c := div_nonneg (le_trans (by positivity) d) c1.le
  have w744651 : 0 ≤ |C| * (1 + R) ^ e := by positivity
  generalize |C| * (1 + R) ^ e = T at w450000 w744651
  have w824431 : v974390 D x y / c ≤ T * S := by
    linarith [mul_le_mul_of_nonneg_right (w450000.trans (mul_le_mul_of_nonneg_left w303567 w744651)) (add_nonneg zero_le_one d0),
      mul_le_mul_of_nonneg_left w570428 (mul_nonneg w744651 (p0.le.trans s))]
  linarith [Real.le_sqrt_of_sq_le ((le_div_iff₀' w310890).2 (d.trans ((div_le_iff₀ c1).1 w824431))), norm_sub_norm_le y x]
theorem w861642 (nm : w181703) {a : D.w498032} (p : w * k ≠ 0) (l : w135607 a k f) {C' : ℝ} (h : ∀ y ∈ D.X, ‖f y ^ w‖ ≤ C' * ‖g y‖ ^ k) (C : ℝ) :
    ∃ R, ∀ y ∈ a.set, w225675 D w g y < C → ‖y‖ ≤ R := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨R, r⟩ := w278090 nm a (1 + (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2)
  refine ⟨R, fun y ⟨t, t0, x, m, tr⟩ s => r t t0 x m y tr ?_⟩
  have w456038 := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
    (l x m _ y (fun j => by simpa using t0 j) tr) w).trans ((norm_pow _ _).ge.trans (h y tr.1))) 2
  have w475049 := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ w923726 s.le 2) k
  have w586492 := (w820551 tr.1).le
  rw [w803044] at w475049
  change v376252 D y * ‖D.w825404 (D.e2 (a.w366591 fun j => I * t j)) x‖ ^ 2 ≤ _
  generalize ‖D.w825404 (D.e2 (a.w366591 fun j => I * t j)) x‖ = J at w456038
  have w303567 : (v376252 D y * J ^ 2) ^ (w * k) ≤ (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2 := (le_div_iff₀ (by positivity)).2
    (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right w456038 (pow_nonneg w586492 (w * k))).trans
      (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left w475049 (sq_nonneg C')).trans_eq (by ring)))))
  exact (le_total _ 1).elim (fun q => q.trans (le_add_of_nonneg_right (by positivity))) fun q =>
    ((le_self_pow₀ q p).trans w303567).trans (le_add_of_nonneg_left zero_le_one)

theorem w749805 (w130284 : v783488.w832119) (w457948 : v783488.v824674) (w321856 : w964983.v715206.w546966) (nm : w181703) : w487890 := fun D M w r z β J M0 d hz hβ => by
  obtain ⟨c, -⟩ := w130284 D
  refine and_assoc.1 ⟨w846315 w457948 w321856 c M0 d (w632733.w377580.w934566 v926915 v276023 c) hβ.2 (fun j => hz (J j)) fun _ => rfl, fun C w579066 h => ?_⟩
  obtain ⟨𝒞, f1, f2, w207706⟩ := w321856 D M M0 d
  have n : ∀ y, ‖(‖z y‖ : ℂ)‖ = ‖z y‖ := fun y => by rw [norm_real, norm_norm]
  have : ∀ a ∈ 𝒞, ∃ R, ∀ y ∈ a.set, w225675 D w (fun y => ‖z y‖) y < C → ‖y‖ ≤ R := fun a m => by
    obtain ⟨k, f, w450000, hf, l⟩ := w207706 a m
    obtain ⟨C', b⟩ := h k (f ^ w) ⟨(w902096 D).pow_mem hf.1 w, fun γ i y m => by
      rw [Pi.pow_apply, Pi.pow_apply, hf.2 γ i y m, mul_pow, ← pow_mul, mul_comm k]⟩
    exact w861642 nm (mul_pos w579066 w450000).ne' l (C' := C') (fun y m => by rw [n]; exact b y m) C
  choose! R hR using this
  obtain ⟨R', hR'⟩ := (f1.image R).bddAbove
  refine ⟨D.X ∩ closedBall 0 R', Set.inter_subset_left, (isCompact_closedBall _ _).inter_left (v926915 _ D.L _ D.mem).2.2.2.1,
    fun y m => not_lt.1 fun s => m.2 ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m.1
  refine ⟨γ⁻¹, inv_mem i, v089970 γ y, ⟨w893910 (w206181 i) m.1, mem_closedBall_zero_iff.2 ((hR a ha _ q ?_).trans (hR' ⟨a, ha, rfl⟩))⟩, by
    rw [← w964983.P.w963817, inv_mul_cancel, w964983.P.v834731]⟩
  rwa [w191001 (w206181 i) m.1 (by
    rw [n, n, show z (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w • z y from funext fun l => (hz l).2 γ i y m.1, norm_smul, norm_pow]), w225675, n]

end w581521.w926680.H
