import P.M76206
import P.M34913

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w249253
open Matrix w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A w581521.w569026.w708367
open W (w137743 w093127 w039537 v699051 w748115 w921278)
theorem w771456 (D D' : w063846) (p : Matrix (Fin D.n) (Fin D'.n) ℚ) (N : ℕ) (s : v699051 D) (s' : v699051 D') (b : w748115 D' D p N N)
    (k' : |(w825663 D'.L ℤ).det| ≤ N) :
    ∃ q, 0 < q ∧ q ≤ (N + 2) ^ 5 ∧ ∀ M, ∀ γ' ∈ D'.w499190 (M * q), ∃ γ ∈ D.w499190 (3 * M), w277309 γ * p = p * w277309 γ' := by
  obtain ⟨q, q0, w087246, hq⟩ := w773418.1 b.1
  choose P w188036 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : w063846, (w825663 D.L ℤ).det ≠ 0 := fun D z => w084195 (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (w825663 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, w644468⟩ : ∃ d, d = (w825663 D.L ℤ).det * (w825663 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (w644468 ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [w644468, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have w246276 : ∀ {n} (A B : w427199 n ℤ), w234091.w277309 (A * B) = w234091.w277309 A * w234091.w277309 B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have w087246 : ∀ {n}, w234091.w277309 (1 : w427199 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : w427199 n ℤ), w234091.w277309 (1 + t • A) = 1 + t • w234091.w277309 A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.w499190 (M * (3 * d.natAbs)), ∃ G, w217210 (3 * M) G 1 ∧ w234091.w277309 G * p = p * w277309 γ' ∧ ∀ ω ∈ w137743 D, ω * w234091.w277309 G = w234091.w277309 G * ω := fun γ' h => by
    choose Z z using (((w229411 D' _).1 γ').1 h).2
    have e : w277309 γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • w234091.w277309 (of Z) :=
      (congrArg w234091.w277309 (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, w234091.w608540, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := ext s' (s := w234091.w277309 (of Z)) fun ω w => (w234091.v745273 (Nat.pos_of_ne_zero M0)).1 (by
      have := w489657 ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [w343542] using congrArg (Rat.cast : ℚ → ℝ) (w188036 i j)) t1 t2
    have g : w234091.w277309 (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← w644468, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, w731638⟩ := A γ' h
  obtain ⟨G', -, f2, w207706⟩ := A _ (inv_mem h)
  have w109143 := (((w229411 D' _).1 γ').1 h).1
  have w174531 := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := w174531 ((w246276 ..).trans ((v584265 b (fun ω w => by rw [← mul_assoc, w731638 ω w, mul_assoc, w207706 ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show w277309 γ' * w277309 γ'⁻¹ = 1 from (w619373 γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans w087246.symm))
  let γ : w473129 D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.w954675 D.L (w234091.w277309 G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (w234091.w277309 G) ∘ₗ w447472 D.L ℚ)
      (LinearMap.mulRight ℚ (w234091.w277309 G) ∘ₗ w447472 D.L ℚ ∘ₗ (w234091.w277309 G).mulVecLin)) fun ω w x => by
    change w234091.w277309 G * ad D.L ℚ _ = ad D.L ℚ (w234091.w277309 G *ᵥ _) * w234091.w277309 G
    rw [mulVec_mulVec _ _ ω, ← w731638 ω w, ← mulVec_mulVec, (v276023 w).ad, (v276023 w).ad, ← mul_assoc, ← w731638 ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (v584265 b (fun ω w => by rw [← mul_assoc, w731638 ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, w731638 ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show w277309 γ' * _ = _ from w787498 w109143 x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.w954675 D.L G := fun x => w174531 ((w246276 ..).trans (Eq.trans (by
    rw [show w234091.w277309 (ad D.L ℤ x) = ad D.L ℚ (w684624 x) from w234091.w895498 D.L (Int.castRingHom ℚ) x, hm, ← w234091.w680328]
    exact congrArg (· * _) (w234091.w895498 D.L (Int.castRingHom ℚ) _).symm) (w246276 ..).symm))
  have w253539 : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : w473129 D.n) (g' : w473129 D'.n), L.w954675 D.L g.1 → w277309 g * p = p * w277309 g' → g' ∈ D'.w499190 (M * (3 * d.natAbs)) → v089970 g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : w473129 n), w343542 (w277309 g) = w656176 ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : v089970 g (w039537 p D'.y₀) = w039537 p (v089970 g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show w656176 ℝ g * w343542 p = w343542 p * w656176 ℝ g' by
      simpa only [w932100, r] using congrArg w343542 e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (w656176 ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ w253539, u⟩ (Set.forall_mem_image.2 fun _ c => L.w954675.w715738 (fun x => ?_) (w619373 g).1 (w915505 c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((w229411 D' _).1 g').1 m).1.2.le ⟨_, w253539, rfl⟩))).symm
    rw [w945512, w945512, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg w234091.w674209.w283547 (a (Pi.single i 1))
    rw [map_mul, map_mul, w234091.w674209.w158903, w234091.w674209.w158903, w234091.w674209.w418333, show w729349 (w684624 (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [w729349, w684624, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← v834731 D.X, ← mul_inv_cancel γ, w963817]
    exact Set.image_mono (mv γ⁻¹ _ (hz.v308409 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩
end w581521.w569026.w249253
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A
open W (w997872 v699051 w748115 w039537 v200799 Int)
open w964983 (w731612 v930430 w135607)
open w964983.P (w350410)
open N (v298013 w165337)
open Z.w384949 (w818455 w731153 w104969)
theorem w963729 (cn : w731612) (k : w738794) (w857745 : w260610) (red : w883958) (w665339 : F.w194522) (w092225 : w964983.w388141) (bp : w964983.w412839) (sl : w964983.w067304) (w541791 : w964983.w383603)
    (fg : w541723) (w518440 : w672565) (D H : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : v699051 D) (s' : v699051 H) (b : w748115 H D φ N X) :
    ∃ j : w295602 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ (∀ M w f, 3 ∣ M → D.w387038 M w f → ∀ γ ∈ D.w499190 M, ∀ M', ∀ γ' ∈ H.w499190 M',
      w277309 γ * φ = φ * w277309 γ' → ∀ y ∈ H.X, j (v089970 γ' y) ^ w * f (w343542 φ *ᵥ v089970 γ' y) =
        H.w825404 (v930430 H γ') y ^ (D.n / H.n * w) * (j y ^ w * f (w343542 φ *ᵥ y))) ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.w499190 M', ∃ γ ∈ D.w499190 M, w277309 γ * φ = φ * w277309 γ') →
      D.w387038 M w f → H.w387038 M' (D.n / H.n * w) fun y => j y ^ w * f (w039537 φ y)) ∧ ∀ M w r (z : w295602 D.n ℝ → Fin r → ℂ) Δ M' k f,
        v200799 D M w z Δ → 0 < M' → H.w387038 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (w039537 φ y) := by
  obtain ⟨h, e0, -⟩ := w914547 s' s b
  obtain ⟨u, u1, ⟨-, w854751, w144888, w780697⟩, w991243⟩ := v537254 s' s b cn k w857745
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.w499190 M' → γ ∈ D.w499190 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.w387038 M w f → ∀ γ ∈ D.w499190 M, ∀ M', ∀ γ' ∈ H.w499190 M', w277309 γ * φ = φ * w277309 γ' → ∀ y ∈ H.X,
      u (v089970 γ' y) ^ w * f (w343542 φ *ᵥ v089970 γ' y) = H.w825404 (v930430 H γ') y ^ (e * w) * (u y ^ w * f (w343542 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (w991243 y m).2.1 γ (lm d g) γ' (((w229411 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (w343542 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have w357546 : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.w499190 M', ∃ γ ∈ D.w499190 M, w277309 γ * φ = φ * w277309 γ') → D.w387038 M w f →
      H.w387038 M' (e * w) fun y => u y ^ w * f (w039537 φ y) := fun M M' w f d l a => ⟨w964983.P.w887782 ((w964983.P.w902096 H).mul_mem (pow_mem u1 w)
        (h.w414667 k a.1)) fun y _ => by simp [w039537, w343542], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (w991243 y m).1, law, w357546, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, w064955, w654583, w579066, -⟩ := E.pos
  obtain ⟨c, w518440⟩ := w518440 D.n
  obtain ⟨q, q0, -, w518440⟩ := w518440 D H φ (N + X + (w825663 H.L ℤ).det.natAbs) le_rfl s s' ⟨w708367.w278755 b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (w682902.w441847 (mul_pos w064955 q0) (w654583.mul_right q)) (mul_pos e0 w579066) (fun i => w725121.w484330.2 (w357546 M _ w _ w654583
    (fun γ' g => (w518440 M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.w357546 i))) fun k f F => ?_).2 _ _ k f
      (w682902.w441847 (mul_pos three_pos M0) (dvd_mul_right _ _)) (w725121.w484330.2 (w632733.K.w414554 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := v625225 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := w898133 s' s b
  obtain ⟨𝒞, f1, f2, w207706⟩ := w964983.Y.w183640 red w665339 cn w092225 bp D (M * K) _ _ (mul_pos w064955 K0) n
  rw [ws] at f2 w207706
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, w343542 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (w343542 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, w450000, w979360, ε, ε0, G2⟩ := w207706 a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((w343542 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (w343542 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.w115587.1
    have c2 : (w343542 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, w512593, O, -, w254642, -, w130405⟩ := w541791 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := w130405 _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((w172982 H).1 _ w350410).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) w254642))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := w091202 (E.int _ k₀ _ (mul_pos w064955 K0) (w632733.K.w638585 w979360 w))
    refine ⟨|T| * ((|w854751| * (1 + |R|) ^ w144888) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, w838305, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have w069996 := (w058865 s' s b m).1 (p1 ▸ tr :)
    have w747348 := G2 _ x1 _ _ i0 tr
    have w583709 := congrArg norm ((div_eq_iff (w991243 x w838305).1).2 ((w991243 x w838305).2.2 a a' _ _ y p1 (p2 i0) w069996))
    have w462446 : ‖(u x)⁻¹‖ ≤ |w854751| * (1 + |R|) ^ w144888 := (w780697 x w838305).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have w810668 := hC _ tr.1
    rw [← t2 x w838305 (w254642 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 w512593).trans_le (p2 i0 j)) w069996, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← w583709, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have w847787 := norm_nonneg (D.w825404 (D.e2 (a.w366591 fun j => I * t j)) (w343542 φ *ᵥ x))
    generalize ‖D.w825404 _ _‖ = J at w747348 w847787 ⊢
    have w623347 : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (w343542 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ w450000.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) w450000.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) w747348 w).trans ((norm_pow _ _).ge.trans (w810668.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [w810138.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left w623347 (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) w462446 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((w229411 H 3).1 _).1 g').1
  have := (hC a ha _ (w964983.Y.w285406 i m) (((w991243 y m).2.1 γ (lm (w654583.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.w825404 (v930430 H γ') y ^ (e * w) • u y ^ w • z (w343542 φ *ᵥ y) from funext fun j =>
    law M w _ w654583 (E.w357546 j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (w964983.P.w733844 cn i m).1)) k)
end w581521.w569026.w544176
