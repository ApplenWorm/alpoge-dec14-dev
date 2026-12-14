import P.M99833
import P.M62294
import P.M02392
import P.M82651
import P.M70619

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w249253
open Matrix w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A w581521.w569026.w708367
open W (w137743 w093127 w039537 v699051 w748115 w921278)

theorem w216860 {n : ℕ} {A : w427199 n ℝ} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  have k := map_isIntegral_int (algebraMap ℝ ℂ).mapMatrix h
  rw [← isIntegral_algebraMap_iff (B := ℂ), show algebraMap ℝ ℂ A.trace = ((algebraMap ℝ ℂ).mapMatrix A).trace from by simp [trace],
    trace_eq_sum_roots_charpoly]
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun μ m => ?_
  obtain ⟨P, a, b⟩ := k
  have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ ℂ)) ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval ((algebraMap ℝ ℂ).mapMatrix A) P = 0 from b] at this
  exact ⟨P, a, by_contra fun z => spectrum.mem_iff.1 this (by
    rw [sub_zero]; exact (Ne.isUnit ((Polynomial.eval_map _ μ).trans_ne z)).map _)⟩
theorem w311340 {R : Type} [Ring R] {e A : R} (i : e * e = e) (c : Commute e A) (h : IsIntegral ℤ A) : IsIntegral ℤ (e * A) := by
  obtain ⟨P, a, b⟩ := h
  have k : ∀ P : Polynomial ℤ, e * Polynomial.aeval (e * A) P = e * Polynomial.aeval A P := fun P => by
    simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, mul_smul_comm, c.mul_pow, ← mul_assoc, ← pow_succ', IsIdempotentElem.pow_succ_eq _ i]
  refine ⟨Polynomial.X * P, Polynomial.monic_X.mul a, (map_mul (Polynomial.aeval (e * A)) _ _).trans ?_⟩
  rw [Polynomial.aeval_X, congrArg (· * _) c.eq, mul_assoc, k, show Polynomial.aeval A P = 0 from b, mul_zero, mul_zero]
def v327689 {l m : Type} (A : Matrix l m ℝ) : Prop := ∀ i j, A i j ∈ integralClosure ℤ ℝ
theorem v327689.mul {l m o : Type} [Fintype m] {A : Matrix l m ℝ} {B : Matrix m o ℝ} (h : v327689 A) (k : v327689 B) : v327689 (A * B) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem w446092 {l m : Type} (A : Matrix l m ℤ) : v327689 (A.map (Int.cast : ℤ → ℝ)) := fun _ _ => intCast_mem _ _
variable {D D' : w063846} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : w427199 D.n ℝ}
theorem w310585 (a : v139598 D e) : v327689 (w825663 D.L ℝ * e) := fun i j => by
  have z : ∀ i, ad D.L ℝ (Pi.single i 1) = (D.L.c i).map (Int.castRingHom ℝ) := fun i => by simp [ad, Pi.single_apply]
  rw [show (w825663 D.L ℝ * e) i j = Pi.single i 1 ⬝ᵥ w825663 D.L ℝ *ᵥ e *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply],
    w891079, a.1.ad, ← mul_assoc, a.1, mul_assoc]
  refine w216860 (w311340 a.2.1 (Commute.mul_right (a.1 _).symm (a.1 _).symm) ?_)
  rw [z, z, ← Matrix.map_mul]
  exact map_isIntegral_int (Int.castRingHom ℝ).mapMatrix (Matrix.isIntegral _)
theorem v179057 (D : w063846) : (w825663 D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * w825663 D.L ℝ = ((w825663 D.L ℤ).det : ℝ) • 1 := by
  have := congrArg (Int.castRingHom ℝ).mapMatrix (adjugate_mul (w825663 D.L ℤ))
  rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ] at this
  exact this
theorem w957777 {π s} (a : v139598 D e) (S : Sc D' D π e s) : w825663 D'.L ℝ * s = πᵀ * w825663 D.L ℝ := by
  have k : w825663 D'.L ℝ * (s * π) = πᵀ * w825663 D.L ℝ * π := w307637 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec v (_ * w825663 D.L ℝ), ← mulVec_mulVec _ πᵀ, dotProduct_mulVec u πᵀ, vecMul_transpose, w891079, w891079, S.ad, S.ad,
      S.pm.1.ad, ← Matrix.mul_assoc _ _ s, trace_mul_comm _ s]
    simp only [← Matrix.mul_assoc]
    rw [← S.pm.1 u, Matrix.mul_assoc _ s π, Matrix.mul_assoc _ s π, mul_assoc _ (s * π) (s * π), S.pm.2.1]
  rw [← S.w302158, ← S.w603763, ← Matrix.mul_assoc s, ← Matrix.mul_assoc, k, Matrix.mul_assoc, S.w603763, Matrix.mul_assoc, ← a.1.w825663, ← Matrix.mul_assoc,
    ← transpose_mul, S.f670928]
theorem den (s : v699051 D) (s' : v699051 D') (b : w748115 D' D p N X) {q : ℕ} {P : Matrix _ _ ℤ} (w188036 : P.map (Int.cast : ℤ → ℝ) = (q : ℝ) • w343542 p) {T : w427199 D.n ℚ} {Z : w427199 D'.n ℤ}
    (h : T * p = p * w234091.w277309 Z) (c : ∀ ω ∈ w137743 D, ω * T = T * ω) : ∃ B, w234091.w277309 B = ((w825663 D.L ℤ).det * (w825663 D'.L ℤ).det * q ^ 2 : ℤ) • T := by
  obtain ⟨r, e, σ, a, e1, -, S, -⟩ := v452872 s' s b
  have h' : w343542 T * w343542 p = w343542 p * Z.map (Int.cast : ℤ → ℝ) := by
    rw [← w932100, h, w932100]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have k : (((w825663 D.L ℤ).det : ℝ) * (w825663 D'.L ℤ).det * q ^ 2) • w343542 T = ∑ i, (w825663 D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (w825663 D.L ℝ * e i) *
      P.map (Int.cast : ℤ → ℝ) * Z.map (Int.cast : ℤ → ℝ) * (w825663 D'.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (P.map (Int.cast : ℤ → ℝ))ᵀ * (w825663 D.L ℝ * e i) := by
    rw [← mul_one (w343542 T), ← e1, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc (map _ _) (w825663 D.L ℝ), v179057, w188036, transpose_smul, Matrix.mul_assoc _ _ (w825663 D.L ℝ * e i), Matrix.smul_mul _ (w343542 p)ᵀ, ← (a i).1.w825663,
      ← Matrix.mul_assoc (w343542 p)ᵀ, ← transpose_mul, ← w957777 (a i) (S i)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, one_mul]
    rw [← Matrix.mul_assoc _ (w825663 D'.L ℝ), v179057, ← Matrix.mul_assoc (w343542 p), ← h', Matrix.mul_assoc, ← Matrix.mul_assoc (e i), w207129 c (a i).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.mul_assoc (w343542 T), ← Matrix.mul_assoc (e i), (S i).w603763]
    exact congrArg (· • _) (by ring)
  choose B hB using fun i j => IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := ℝ)
    (x := (((w825663 D.L ℤ).det * (w825663 D'.L ℤ).det * q ^ 2 : ℤ) • T) i j)).1 (by
      have := sum_mem (t := Finset.univ) fun l _ => ((((((w446092 (w825663 D.L ℤ).adjugate).mul (w310585 (a l))).mul (w446092 P)).mul (w446092 Z)).mul
        (w446092 (w825663 D'.L ℤ).adjugate)).mul (w446092 Pᵀ)).mul (w310585 (a l)) i j
      rw [← Matrix.sum_apply, transpose_map, ← k] at this
      convert (mem_integralClosure_iff ..).1 this using 1
      simp [w343542, -zsmul_eq_mul]; simp))
  exact ⟨of B, Matrix.ext hB⟩
open w234091.w674209 in
theorem w489657 {γ : w473129 D.n} (d : 3 ∣ M) (h : γ ∈ D.w499190 M) : ∀ ω ∈ w137743 D, ω * w277309 γ = w277309 γ * ω := fun ω w => by
  obtain ⟨a, b⟩ := ((w229411 D M).1 γ).1 h
  obtain ⟨t, z, -, t0, w337609, -⟩ := w234091.w106430 ω ω
  have w246276 : ∀ A B : w427199 D.n ℤ, w234091.w277309 (A * B) = w234091.w277309 A * w234091.w277309 B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have k : ∀ z, w290879 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := w902996 w234091.w207706 (w396750 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => w234091.w608540) (fun _ _ => γ.mul_inv ▸ w234091.w608540) (w234091.w825642 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨w180654 (w204346 c) _, _, fun x => ?_, k z⟩) z (fun x =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ((w246276 ..).trans (Eq.trans ?_ (w246276 ..).symm))) _ (k z)
  · refine (w234091.v745273 t0).1 ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w337609]
    refine (w246276 z γ.1).symm.trans (Eq.trans (congrArg _ ?_) (w246276 γ.1 z))
    conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.w954675.v308409 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
  · rw [w337609, show w234091.w277309 (ad D.L ℤ x) = _ from w234091.w895498 D.L (Int.castRingHom ℚ) x, smul_mul_assoc, mul_smul_comm, w]

theorem w518440 : w672565 := fun n => ⟨5, fun D D' p N _ s s' b k' => by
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
    exact Set.image_mono (mv γ⁻¹ _ (hz.v308409 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩

end w581521.w569026.w249253
