import P.M38260
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem w777029 {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem w379283 {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have w573381 : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos w573381
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, w777029 hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def w283160 (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem w467949 (P Q y z : Matrix n n ℝ) : w283160 P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem w811561 {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem w109441 {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (w537118 : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (w144888 : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := w537118 y (φ y)
  have e2 := w537118 (φ y) y
  have w694113 := w537118 (φ y) (φ (φ y))
  rw [w144888] at w694113
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h w694113
  rw [w694113, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem w365711 {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (w777029 h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem w402807 {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (w573381 : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, w488775 b H → w488775 b H⁻¹ → w488775 (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have w674330 := mul_nonsing_inv H hd
  have w399631 := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * w674330 - w399631 * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, w573381, smul_mul_assoc]
  refine ⟨fun y => w109441 (w283160 H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, w467949, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (w379283 hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, w573381, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, w573381, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, w573381, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : w488775 (N * b) (H * v) := fun i j => by
      have := w365711 p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := w267958 h2 k
    rwa [← mul_assoc H⁻¹, w399631, one_mul] at this
end gen

theorem w997412 {B : ℝ} {x : v460876 g ℝ} (h : w488775 B x) : w488775 B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem w924198 {B : ℝ} {x : v460876 g ℝ} (h : w488775 B x) : w488775 B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem w194837 (a : v460876 g ℝ) (h : a * a = -1) (z : w662671 g ℝ) : w179415 a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := w953218 a h
  have e : w411305 a * w411305 a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := w243295 fun A => by
    simp only [w227500, w311449, w889865, w868788, w018545, w151683, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have w777271 : (w387423 a a ^ 2 * (w387423 a a ^ 2 + 16) : Module.End ℝ (w662671 g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, w775884, Module.End.ofNat_apply]
    generalize w411305 a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [w179415, LinearMap.add_apply, LinearMap.smul_apply, w777271, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem w518369 : w887261 := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have w513829 := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold w814766 at h3
  unfold w238469 at h2
  generalize w040329 τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * w513829
      - w513829 * a * J (Fin g) ℝ
  have w694113 : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - w513829
  have w033666 : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * w513829 * a - h1
  have w574061 : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, w694113, w033666, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, w694113])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, w194837 a h1, w067630, w930260]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨w677139 (w997412 hB) (w924198 hB), w677139 (w924198 hB) (w997412 hB)⟩
  · have : ∀ A B : v460876 g ℝ, w427383 A ⬝ᵥ w427383 B = (Aᵀ * B).trace := fun A B => by
      simp only [w427383, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change w427383 A ⬝ᵥ w427383 (v987712 _ B) = _
    rw [this, w018545, w574061]; simp only [mul_assoc]⟩

theorem w646576 {𝔩 : Lie g} {A : v460876 g ℚ} (h : A ∈ 𝔩) : toR A ∈ w398963 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem w627527 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : w398963 𝔩 ≤ w398963 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem w275349 (w285968 : w129794) {𝔩 : Lie g} (h : w522554 𝔩) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) : w238469 Y := by
  obtain ⟨𝔰, a, b⟩ := (w285968 g).2.1
  exact (b Y).1 (w627527 (fun A hA => (a A).2 (h A hA)) hY)
theorem w231131 (x y : v460876 g ℤ) : v886128 (x * y) = v886128 x * v886128 y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem w229953 (x y : v460876 g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w461544 (x y : v460876 g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem w998303 {α : w467740 g} {𝔩 w431854 : Lie g} (h : w773707 (v886128 α.1) 𝔩 w431854) (A : v460876 g ℚ) : A ∈ 𝔩 ↔ w919917 ℚ α A ∈ w431854 := by
  rw [h A, show (v886128 α.1)⁻¹ = w154094 ℚ α⁻¹ from w155566 α]; rfl
theorem w734718 {R : Type} [CommRing R] (α : w467740 g) (x : v460876 g R) : (w919917 R α x).trace = x.trace := by
  rw [w919917, trace_mul_comm, ← mul_assoc, w428556, one_mul]

theorem w925351 : w403127 := fun l1 _ w285968 w924829 _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (w613553 g × w613553 g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, w087246, w105579, w358612⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, w142267⟩ := w924829 g 𝔩 τ hn
  obtain ⟨w747348, w583709, w462446, w810668⟩ := w142267 N v hp
  change ∀ Y, v987712 (w678029 v) Y ∈ _ at w747348
  change ∀ Y ∈ _, v987712 (w678029 v) Y = _ at w583709
  change ∀ Y Z, (v987712 (w678029 v) Y * Z).trace = (Y * v987712 (w678029 v) Z).trace at w462446
  change ∀ Y, v987712 (w678029 v) _ = _ * v987712 (w678029 v) Y - v987712 (w678029 v) Y * _ at w810668
  change ∀ A B, w427383 A ⬝ᵥ H *ᵥ w427383 B = _ at w358612
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have w573381 : w678029 v * w678029 v = (N : ℝ) • w678029 v := w243295 fun Y => by rw [w889865, v501751, w583709 _ (w747348 Y)]
  have w513829 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ w398963 𝔩, ∀ B, w427383 Y ⬝ᵥ H *ᵥ w427383 B = (w040329 τ * Y * w040329 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (w275349 w285968 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * w040329 τ * B * w040329 τ) = Y * w040329 τ * B * w040329 τ := by
      linear_combination (norm := noncomm_ring) -(w513829 * Y * w040329 τ * B * w040329 τ)
    rw [w358612, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (w678029 v)ᵀ * H * w678029 v = (N : ℝ) • ((w678029 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (w747348 (v482476 x)) (v482476 y)
    have e2 := k _ (w747348 (v482476 x)) (v987712 (w678029 v) (v482476 y))
    rw [← w462446, w583709 _ (a1 _ (w747348 (v482476 x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (w678029 v *ᵥ x) ⬝ᵥ H *ᵥ (w678029 v *ᵥ y) = _ • ((w678029 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (w678029 v)ᵀ * H = H * w678029 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, w777029 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := w402807 hH hN hs w573381
  refine ⟨w243295 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((w285968 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α w431854 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [w775884, w227500, w889865, w868788, w471671, w810668, sub_self]
  · rw [w087246, w087246]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (w379283 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine w006661 (w001993.1 (f2 _ (w105579 B h).1 (w105579 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => v987712 z (toR A)) hx
    simp only [w775884, w227500, w889865, w868788, w471671, w583709 _ (w646576 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((w398963 𝔩).smul_mem_iff hN.ne').1 (e ▸ w747348 _)
  · obtain ⟨c1, c2⟩ := hp.2 (v987712 (w416691 α⁻¹) A)
    have e : ∀ (β : w467740 g) X, v886128 (v987712 (w416691 β) X) = w919917 ℚ β (v886128 X) := fun β X => by
      rw [w923733, w231131, w231131]; rfl
    rw [w889865, w889865, e]
    refine ⟨(w998303 hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (w919917 ℚ α⁻¹ Y) ((w998303 hc _).2 (by rwa [w571660]))
    rw [← w734718 α, w501556, w560700, w571660, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← w571660 α (v886128 A)]
    simp only [w919917, mul_smul_comm, smul_mul_assoc]

end w810138.w527224.G
