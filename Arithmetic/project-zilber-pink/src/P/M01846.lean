import P.M68521

set_option autoImplicit false
noncomputable section
namespace v805736.w305071
open Matrix Complex w810138
open v805736.w693728 (w747341 v439092 v481252 w290682)
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
namespace N

def w810407 (X Y Z : v460876 g ℝ) : ℝ := (X * Y * X * Z).trace
theorem w501030 (X Y Z : v460876 g ℝ) : w810407 X (Y + Z) (Y + Z) = w810407 X Y Y + 2 * w810407 X Z Y + w810407 X Z Z := by
  have : (X * Y * X * Z).trace = (X * Z * X * Y).trace := by
    rw [mul_assoc (X * Y), trace_mul_comm, ← mul_assoc]
  simp only [w810407, mul_add, add_mul, trace_add, this]
  ring
theorem w852698 {Y Z : v460876 g ℝ} (a : w238469 Y) (b : w238469 Z) (t : ℝ) : w238469 (Y + t • Z) := by
  unfold w238469 at *
  rw [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add, a, b,
    smul_zero, add_zero]
section
variable (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) {Y Z : v460876 g ℝ} (a : w238469 Y)
include l1 h a
theorem w326600 : (w814766 τ)⁻¹ * Yᵀ * w814766 τ = w040329 τ * Y * w040329 τ := by
  have s := ((l1 g).1 τ h).1
  rw [show (w814766 τ)⁻¹ = -(w040329 τ * J _ ℝ) from inv_eq_right_inv (by
    rw [w814766, neg_mul_neg, mul_assoc, ← mul_assoc (w040329 τ), s, neg_one_mul, mul_neg, J_squared, neg_neg]), w814766]
  unfold w238469 at a
  linear_combination (norm := noncomm_ring) w040329 τ * J (Fin g) ℝ * a * w040329 τ - w040329 τ * J_squared (Fin g) ℝ * Y * w040329 τ
theorem w426042 : (Yᵀ * w814766 τ * Y * (w814766 τ)⁻¹).trace = w810407 (w040329 τ) Y Y := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, w326600 l1 h a, w810407]
theorem w427020 (n : Y ≠ 0) : 0 < w810407 (w040329 τ) Y Y := by
  have p := ((l1 g).1 τ h).2.2.1
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := Y.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, w426042 l1 h a] at this
theorem w468761 : 0 ≤ w810407 (w040329 τ) Y Y := by
  obtain rfl | n := eq_or_ne Y 0
  exacts [by simp [w810407], (w427020 l1 h a n).le]
theorem w345936 (b : w238469 Z) : 2 * |(Z * Y).trace| ≤ w810407 (w040329 τ) Y Y + w810407 (w040329 τ) Z Z := by
  obtain ⟨s, c, -⟩ := (l1 g).1 τ h
  have k : w238469 (w040329 τ * Z * w040329 τ) := by
    unfold w238469 at *
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (w040329 τ)ᵀ * Zᵀ * c - (w040329 τ)ᵀ * b * w040329 τ + c * Z * w040329 τ
  have e : w040329 τ * (w040329 τ * Z * w040329 τ) * w040329 τ = Z := by
    linear_combination (norm := noncomm_ring) s * Z * w040329 τ * w040329 τ - Z * s
  have p := fun t => w468761 l1 h (w852698 a k t)
  simp only [w501030] at p
  simp only [w810407, mul_smul_comm, smul_mul_assoc, e, trace_smul, smul_eq_mul, trace_mul_comm Z (_ * _)] at p ⊢
  rcases abs_cases (Z * Y).trace with x | x <;> linarith [p 1, p (-1)]
end

def w283547 : v460876 g ℤ →+* v460876 g ℝ := (Int.castRingHom ℝ).mapMatrix
theorem w131990 (A : v460876 g ℤ) : toR (v886128 A) = w283547 A := by ext; simp [toR, v886128, w283547]
theorem w996366 (δ : w467740 g) : w283547 δ⁻¹.1 * w283547 δ.1 = 1 := by
  rw [← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact map_one _
def ad (δ : w467740 g) : v460876 g ℝ →ₐ[ℝ] v460876 g ℝ :=
  .ofLinearMap (.mulRight ℝ (w283547 δ⁻¹.1) ∘ₗ .mulLeft ℝ (w283547 δ.1))
    ((congrArg (· * _) (mul_one _)).trans (mul_eq_one_comm.1 (w996366 δ))) fun A B => (w305071.D.w040872 (w996366 δ) A B).symm
theorem v620455 (δ : w467740 g) (Y : v460876 g ℝ) : ad δ Y = w283547 δ.1 * Y * w283547 δ⁻¹.1 := rfl
theorem w391617 (δ : w467740 g) (Y : v460876 g ℝ) : (ad δ Y).trace = Y.trace := by
  rw [v620455, trace_mul_comm, ← mul_assoc, w996366, one_mul]
theorem w301467 (δ : w467740 g) (X Y Z : v460876 g ℝ) : w810407 (ad δ X) (ad δ Y) (ad δ Z) = w810407 X Y Z := by
  simp only [w810407, ← map_mul, w391617]
theorem w872350 (δ : w467740 g) {Y : v460876 g ℝ} (a : w238469 Y) : w238469 (ad δ Y) := by
  have s := congrArg w283547 (SymplecticGroup.mem_iff'.1 δ.2)
  rw [map_mul, map_mul, show w283547 (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ _, show w283547 δ.1ᵀ = (w283547 δ.1)ᵀ from rfl] at s
  have i := mul_eq_one_comm.1 (w996366 δ)
  have j := congrArg transpose i
  unfold w238469 at *
  rw [transpose_mul, transpose_one] at j
  rw [v620455, transpose_mul, transpose_mul]
  generalize w283547 δ⁻¹.1 = b at *
  generalize w283547 δ.1 = r at *
  linear_combination (norm := noncomm_ring) bᵀ * a * b + bᵀ * Yᵀ * s * b + bᵀ * s * Y * b
    - bᵀ * Yᵀ * rᵀ * J (Fin g) ℝ * i - j * J (Fin g) ℝ * r * Y * b
theorem w604895 (w079641 : v972529) (δ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : w040329 (v089970 δ.1 τ) = ad δ (w040329 τ) := by
  rw [(w079641 g).1, (((w079641 g).2.2.2 _ ((w079641 g).2.1 δ).1).2 τ h).2.1, w131990, inv_eq_left_inv (w996366 δ), v620455]
variable (K : w704127 Q g)
theorem w004446 : ∃ (D : ℕ) (C : Fin m → v460876 g ℤ), 0 < D ∧ ∀ i, w283547 (C i) = (D : ℝ) • K.w321856 ℝ (Pi.single i 1) := by
  let q := fun p : Fin m × w613553 g × w613553 g => K.c p.1 p.2.1 p.2.2
  choose k hk using fun p => Finset.dvd_prod_of_mem (fun p => (q p).den) (Finset.mem_univ p)
  refine ⟨_, fun i => .of fun a b => k (i, a, b) * (q (i, a, b)).num,
    Finset.prod_pos fun p (_ : p ∈ Finset.univ) => (q p).den_pos, fun i => Matrix.ext fun a b => ?_⟩
  rw [hk (i, a, b), w704127.w321856, Fintype.linearCombination_apply_single, one_smul]
  change ((_ * _ : ℤ) : ℝ) = _ * (q (i, a, b) : ℝ)
  rw [Int.cast_mul, ← Rat.cast_intCast (q _).num, ← Rat.mul_den_eq_num]
  push_cast; ring
theorem v220345 (δ : w467740 g) (h : w599178 m ℤ) (e : ∀ v, ad δ (K.w321856 ℝ v) = K.w321856 ℝ (v385319 ℝ h *ᵥ v)) : K.Lift (v886128 δ.1) h 1 := fun v => by
  have c : ∀ v, toR (K.w321856 ℚ v) = K.w321856 ℝ fun i => v i := fun v => Matrix.ext fun _ _ => by
    simp [toR, w704127.w321856, Fintype.linearCombination_apply, Matrix.sum_apply]
  have t : ∀ A B : v460876 g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ?_
  change toR _ = toR _
  rw [one_smul, t, t, c, c, w131990, show (fun i => ((v385319 ℚ h *ᵥ v) i : ℝ)) = v385319 ℝ h *ᵥ fun i => v i from
    funext fun i => by simp [v385319, mulVec, dotProduct], ← e, v620455, mul_assoc, w996366, mul_one]
end N
open N

theorem w807418 (l1 : v804937) (w079641 : v972529) (alg : w655437) (w443008 : w453472) : w112108 := by
  intro m g Q K N w314287 z hz
  obtain ⟨-, q0, al, -⟩ := alg m g Q K
  obtain ⟨p1, p2, -⟩ := w443008 m g Q K
  have sp := fun v => ((al ℝ).2.1 v).1
  have tr := fun v w => (((al ℝ).2.1 v).2 w).2.1
  have w456816 : ∀ z ∈ K.v010796, ∀ v, ∃ w, w040329 (K.w076561 z) * K.w321856 ℝ v * w040329 (K.w076561 z) = K.w321856 ℝ w := fun z h v =>
    let ⟨_, _, _, _, e⟩ := (p1 z h.1).2.2.2
    ⟨_, by rw [(p2 z h).2.1, e, ← map_neg]⟩
  clear al p1 alg w443008
  obtain ⟨D, C, w109557, hC⟩ := w004446 K
  obtain ⟨N₂, hN⟩ := exists_nat_gt (∑ i, w810407 (w040329 (K.w076561 z)) (K.w321856 ℝ (Pi.single i 1)) (K.w321856 ℝ (Pi.single i 1)))
  have w586492 := K.pos
  refine ⟨2 * g * D ^ 2 * Q.det.natAbs ^ 2 * (N * (N₂ + 1)), by positivity, fun δ c ⟨z', hz', w337609⟩ => ?_⟩
  choose X hX using c
  have w417174 : w283547 δ.1 = 1 + (2 * g * D ^ 2 * Q.det ^ 2 * (N * (N₂ + 1)) : ℝ) • w283547 (.of X) := by
    rw [← sub_eq_iff_eq_add', ← map_one w283547, ← map_sub]
    ext i j
    refine (congrArg (Int.cast : ℤ → ℝ) (hX i j)).trans ?_
    simp [w283547]
  obtain ⟨V, hV⟩ : ∃ V : w599178 m ℤ, ∀ i j, (Q * V) i j = -Q.det ^ 2 * (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace :=
    ⟨-Q.det • (Q.adjugate * .of fun i j => (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace), fun i j => by
      rw [Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; ring⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + (N * (N₂ + 1) : ℤ) • V := ⟨_, rfl⟩
  let y := (ad δ).toLinearMap ∘ₗ K.w321856 ℝ - K.w321856 ℝ ∘ₗ (v385319 ℝ M).mulVecLin
  have hy : ∀ v, ad δ (K.w321856 ℝ v) = y v + K.w321856 ℝ (v385319 ℝ M *ᵥ v) := fun v => (sub_add_cancel _ _).symm
  clear_value y
  have w419095 : ∀ v, w238469 (y v) := fun v => by simpa [hy] using w852698 (w872350 δ (sp v)) (sp (v385319 ℝ M *ᵥ v)) (-1)
  have h0 : ∀ i j, (K.w321856 ℝ (Pi.single i 1) * y (Pi.single j 1)).trace = 0 := fun i j => by
    have a := congrArg (Int.castRingHom ℝ) (hV i j)
    rw [map_mul, AddMonoidHom.map_trace] at a
    change _ = _ * (w283547 _).trace at a
    have b : ∀ Y, ad δ Y = Y + (w283547 δ.1 * Y - Y * w283547 δ.1) * w283547 δ⁻¹.1 := fun Y => by
      rw [sub_mul, mul_assoc Y, mul_eq_one_comm.1 (w996366 δ), mul_one, add_sub_cancel, v620455]
    rw [eq_sub_of_add_eq (hy _).symm, b, w417174, add_mul 1, mul_add (K.w321856 ℝ _) 1, one_mul, mul_one, add_sub_add_left_eq_sub,
      mul_sub, mul_add (K.w321856 ℝ _), trace_sub, trace_add, tr, tr, mulVec_mulVec, ← w305071.D.w932971, hM, mul_add Q, mul_one, Matrix.mul_smul Q]
    simp only [map_mul, map_sub, hC, mul_smul_comm, smul_mul_assoc, ← smul_sub, trace_smul, smul_eq_mul, eq_intCast,
      v385319, mulVec_single_one, single_one_dotProduct, col_apply, map_apply, Matrix.add_apply, Matrix.smul_apply] at a ⊢
    push_cast at a ⊢
    linear_combination 2 * g * (N * (N₂ + 1)) * a
  have h1 : ∀ w v, (K.w321856 ℝ w * y v).trace = 0 := fun w v => by
    rw [pi_eq_sum_univ' v, map_sum, pi_eq_sum_univ' w, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, h0,
      smul_zero, Finset.sum_const_zero]
  have h2 : ∀ v w, (y v * y w).trace = -2 * g * v ⬝ᵥ v385319 ℝ (Q - Mᵀ * Q * M) *ᵥ w := fun v w => by
    have := w391617 δ (K.w321856 ℝ v * K.w321856 ℝ w)
    rw [map_mul, hy, hy, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm _ (K.w321856 ℝ _), h1,
      h1, tr, tr, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    rw [show v385319 ℝ (Q - Mᵀ * Q * M) = v385319 ℝ Q - v385319 ℝ (Mᵀ * Q * M) by ext; simp [v385319], w305071.D.w932971, w305071.D.w932971, sub_mulVec,
      dotProduct_sub, show v385319 ℝ Mᵀ = (v385319 ℝ M)ᵀ from rfl]
    linarith
  have s := (p2 z hz).1
  have s' := (p2 z' hz').1
  have e' : w040329 (K.w076561 z') = ad δ (w040329 (K.w076561 z)) := w337609 ▸ w604895 w079641 δ s
  have h3 : ∀ w v, w810407 (w040329 (K.w076561 z')) (K.w321856 ℝ w) (y v) = 0 := fun w v =>
    (w456816 z' hz' w).elim fun u e => by rw [w810407, e, h1]
  have h4 : ∀ i, w810407 (w040329 (K.w076561 z')) (y (Pi.single i 1)) (y (Pi.single i 1)) < N₂ := fun i => by
    refine lt_of_le_of_lt ?_ ((Finset.single_le_sum (fun i _ => w468761 l1 s (sp _)) (Finset.mem_univ i)).trans_lt hN)
    rw [← w301467 δ (w040329 (K.w076561 z)), ← e', hy, w501030, h3]
    linarith [w468761 l1 s' (sp (v385319 ℝ M *ᵥ Pi.single i 1))]
  have h5 : Q - Mᵀ * Q * M = 0 := Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (m := N₂ + 1) ⟨N * (-(Vᵀ * Q * M + Q * V)) i j, ?_⟩ ?_
    · rw [show Q - Mᵀ * Q * M = (N * (N₂ + 1) : ℤ) • -(Vᵀ * Q * M + Q * V) by
        nth_rewrite 1 [hM]
        rw [transpose_add, transpose_one, transpose_smul, add_mul, add_mul, one_mul]
        nth_rewrite 1 [hM]
        simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc]
        module, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := w345936 l1 s' (w419095 (Pi.single j 1)) (w419095 (Pi.single i 1))
      rw [h2, mulVec_single_one, single_one_dotProduct, col_apply, v385319, map_apply, abs_mul, abs_mul, abs_neg, abs_two,
        Nat.abs_cast] at this
      have g1 : (1 : ℝ) ≤ g := by exact_mod_cast w586492
      have : |(((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)| < N₂ + 1 := by
        nlinarith [h4 i, h4 j, abs_nonneg (((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)]
      exact_mod_cast this
  have w911673 := v220345 K δ M fun v => by
    obtain ⟨u, e⟩ := w456816 z hz v
    have a := congrArg (fun Y => (ad δ Y * y v).trace) e
    simp only [map_mul, ← e', hy, mul_add, add_mul, trace_add, h1, h2, h5] at a
    rw [hy, by_contra fun n : y v ≠ 0 => (w427020 l1 s' (w419095 v) n).ne' (by
      have b := h3 (v385319 ℝ M *ᵥ v) v
      rw [w810407] at b ⊢
      rw [b] at a
      simpa [v385319] using a), zero_add]
  rw [sub_eq_zero] at h5
  have d := congrArg det h5
  rw [det_mul, det_mul, det_transpose, mul_right_comm, eq_comm, mul_eq_right₀ q0] at d
  obtain ⟨h, rfl⟩ := (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ d)
  have t : ∀ δ : w467740 g, v886128 δ⁻¹.1 * v886128 δ.1 = 1 := fun δ => by
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨h, ⟨h5.symm, Set.Subset.antisymm ?_ fun w hw => ⟨v481252 h⁻¹ w, ((p2 w hw).2.2.2.2 δ⁻¹ h⁻¹
    (w305071.D.w890894 w911673 (one_mul 1) (mul_eq_one_comm.1 (t δ)) (t δ) h.mul_inv)).1, ?_⟩⟩, fun i j => ?_, w911673⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((p2 w hw).2.2.2.2 δ h w911673).1
  · change v385319 ℂ _ *ᵥ v385319 ℂ _ *ᵥ w = w
    rw [mulVec_mulVec, ← w305071.D.w932971, h.mul_inv, w305071.D.w003092, one_mulVec]
  · rw [hM, add_sub_cancel_left]
    exact (dvd_mul_right _ _).mul_right _

end v805736.w305071
