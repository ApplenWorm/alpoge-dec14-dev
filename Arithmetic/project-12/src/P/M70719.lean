import P.M88889
import P.M54093

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w219236 : w983617 := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm w573381 hj hA hB h12 w341115 v0
  haveI := hR.w795022
  obtain ⟨C, hx, hz, hp, hz', w683721⟩ := hR.v627290 h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, w351345 ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.w743370).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := w573381.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : v035323 K (a 1)) x, R.ρ x (v594492 K (a 1)) ≠ 0 := fun R x e =>
    R.w225942 x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : o153732 ((C.z - 1) ^ 2 + w484959 j hj1 * (C.z - 1) - (w484959 v hv1 * (1 + v594492 K (a 1))) ^ 2) <
      o153732 (w484959 v hv1 : w321541 K (a 1)) ^ 2 := by
    rw [w217305]
    have e : (((C.z - 1) ^ 2 + w484959 j hj1 * (C.z - 1) - (w484959 v hv1 * (1 + v594492 K (a 1))) ^ 2 : w321541 K (a 1)) : F) =
        w233073 a ^ 2 + algebraMap K F j * w233073 a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [w233073, ← hz]; push_cast [w503639, w285130]; all_goals ring
    exact (congrArg (v885041 K (a 1)) e).trans_lt (v574918.v885041 h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : o153732 ((C.x - v594492 K (a 1)) ^ 2 + w484959 j hj1 * (C.x - v594492 K (a 1)) * v594492 K (a 1) -
      (w484959 v hv1 * (1 + v594492 K (a 1))) ^ 2) < o153732 (w484959 v hv1 : w321541 K (a 1)) ^ 2 := by
    rw [w217305]
    have e : (((C.x - v594492 K (a 1)) ^ 2 + w484959 j hj1 * (C.x - v594492 K (a 1)) * v594492 K (a 1) -
        (w484959 v hv1 * (1 + v594492 K (a 1))) ^ 2 : w321541 K (a 1)) : F) =
        w776876 a ^ 2 + algebraMap K F j * w776876 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [w776876, ← hx]; push_cast [w503639, w285130]; all_goals ring
    exact (congrArg (v885041 K (a 1)) e).trans_lt (v574918.v885041 h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have w503105 : o153732 ((w484959 v hv1 * (1 + v594492 K (a 1))) ^ 2 : w321541 K (a 1)) ≤ o153732 (w484959 v hv1 : w321541 K (a 1)) ^ 2 := by
    rw [w627039]; exact pow_le_pow_left₀ (w267802 _) (w597236 _ _) 2
  have w173450 : o153732 (w484959 j hj1 : w321541 K (a 1)) ≤ o153732 (w484959 v hv1 : w321541 K (a 1)) := by rw [w217305, w217305]; exact hj
  have w763186 : o153732 (C.z - 1) ≤ o153732 (w484959 v hv1 : w321541 K (a 1)) := w363264 w173450 w503105 hA' (w267802 _)
  have w624407 : o153732 (C.x - v594492 K (a 1)) ≤ o153732 (w484959 v hv1 : w321541 K (a 1)) :=
    w363264 (f := C.x - v594492 K (a 1)) (c := w484959 j hj1 * v594492 K (a 1)) (w := (w484959 v hv1 * (1 + v594492 K (a 1))) ^ 2)
      ((w597236 _ _).trans w173450) w503105 ((congrArg o153732 (by ring)).trans_lt hB') (w267802 _)
  have w540155 : o153732 (w484959 v hv1 : w321541 K (a 1)) < 1 := by rw [w217305]; exact w573381
  have w231077 : ∀ (R : v035323 K (a 1)) x, R.ρ x C.x = R.ρ x (v594492 K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (w624407.trans_lt w540155) x)
  have w515189 : ∀ (R : v035323 K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (w763186.trans_lt w540155) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have w761988 : o153732 (C.x * v594492 K (a 1)) = 1 := by
    have := C.v959090 (u := C.x * v594492 K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, w231077]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, w276962] at this
  have nz : o153732 C.z = 1 := by
    have := C.v959090 (u := C.z) (g := 1) (fun R x => by rw [w515189]; exact one_ne_zero)
    rwa [mul_one, w276962] at this
  have w456038 : ‖k‖ ≤ 1 := by
    have b : v885041 K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          w837989 D a la 0 1 - (w837989 D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact w582664 (hR.1.le 0 1).2.w743370 ((h12.w249270 h2).trans (max_le (hvm.trans w573381).le zero_le_one))
    rw [w504797] at b
    have e2 : v885041 K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact w761988
    rw [e2, mul_one] at b
    exact b
  have w214971 : ‖k'‖ ≤ 1 := by
    have b : v885041 K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = w837989 D a la 2 3 - (w837989 D a la 2 3 - algebraMap K F k' * a 2) := by ring
      rw [e]
      exact w582664 (hR.1.le 2 3).2.w743370 ((w341115.w249270 h2).trans (max_le (hvm.trans w573381).le zero_le_one))
    rw [w504797] at b
    have e2 : v885041 K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have w285284 : o153732 (v594492 K (a 1) * C.x' - C.x * C.t' - w484959 k w456038 * C.x * v594492 K (a 1)) ≤ m := by
    have e : ((v594492 K (a 1) * C.x' - C.x * C.t' - w484959 k w456038 * C.x * v594492 K (a 1) : w321541 K (a 1)) : F) =
        w837989 D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← w683721, ← hx]; push_cast [w503639, w285130]; all_goals ring
    exact (congrArg (v885041 K (a 1)) e).trans_le ((h12.w249270 h2).trans (max_le le_rfl hm.le))
  have w853189 : o153732 (C.z' - w484959 k' w214971 * C.z) ≤ m := by
    have e : ((C.z' - w484959 k' w214971 * C.z : w321541 K (a 1)) : F) = w837989 D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [w503639]; all_goals ring
    exact (congrArg (v885041 K (a 1)) e).trans_le ((w341115.w249270 h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, w289069, hγ⟩ := C.w579619 (w210522 v hv1) (w210522 j hj1) (w210522 k w456038) (w210522 k' w214971)
    (w731569 (by rw [w217305]; exact norm_pos_iff.2 v0)) w173450 hm.le hA' hB' w285284 w853189
  obtain ⟨w331914, w528902⟩ := w289069
  refine ⟨w331914 + k - k', w351345 ?_⟩
  rw [w217305] at hγ
  have e : ((C.p - (γ + w484959 k w456038 - w484959 k' w214971) * C.x * C.z : w321541 K (a 1)) : F) =
      w837989 D a la 0 2 - algebraMap K F (w331914 + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [w503639, w528902, map_add, map_sub]; all_goals ring
  rw [← e]
  exact hγ

end w439130.w208215
