import P.M34913
import P.M89270
import P.M27617
import P.M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w249253
open Matrix w581521.L w581521.w240050.w620167 w581521.w926680 w581521.w926680.A w581521.w569026.w708367
open W (w137743 w093127 w039537 v699051 w748115 w921278)
variable {D D' : w063846} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : w427199 D.n ℝ}
theorem w108473 : w540033 := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, w087246, hq⟩ := w773418.1 b.1
  choose P w188036 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : w063846, (w825663 D.L ℤ).det ≠ 0 := fun D z => w084195 (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (w825663 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, w644468⟩ : ∃ d, d = (w825663 D.L ℤ).det * (w825663 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq w644468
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
    obtain ⟨_, c⟩ := w132829 s' (s := w234091.w277309 (of Z)) fun ω w => (w234091.v745273 (Nat.pos_of_ne_zero M0)).1 (by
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
