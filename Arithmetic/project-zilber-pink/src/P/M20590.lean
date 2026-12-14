import P.M73508
import P.M44485
import P.M74127
import P.M04123
import P.M33608
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix w810138
open w810138.w527224 (w488775)
open w228282.w642562.w641763 (v644959 w786714 w719271)
open w228282.w642562.G (w292559 w756336 w983115 w230034 w838420 w337954 w796599)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w773239 (l1 : v804937) {τ : w300491 g} (hτ : τ ∈ w499241 g) {z : v460876 g ℝ} (h : z * w040329 τ = w040329 τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := w810138.w527224.G.w379283 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have w513829 := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(w040329 τ * J (Fin g) ℝ)) (by
    unfold w814766; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - w513829), transpose_transpose,
    show zᵀ * w814766 τ * z * -(w040329 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold w814766
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * w040329 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem w386662 (l1 : v804937) (w079641 : v972529) (w085608 : w230523.w042989) : w719271 := by
  intro g 𝒯 γ x ⟨τ₀, h₀⟩ hs h4 hst hx
  let φ : v460876 g ℤ →+* v460876 g ℝ := (Int.castRingHom ℝ).mapMatrix
  have w587322 : ∀ z, toR (v886128 z) = φ z := fun z => by ext i j; simp [toR, v886128, φ]
  have e1 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, w047994.w842521, map_one]
  let A : AddSubgroup (v460876 g ℤ) :=
    { carrier := {z | ∀ τ ∈ 𝒯, φ z * w040329 τ = w040329 τ * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ.1 * z * γ⁻¹.1 ∈ A := fun z hz τ h => by
    have a := hz _ (hst τ h)
    rw [(w079641 g).1, (((w079641 g).2.2.2 _ ((w079641 g).2.1 γ⁻¹).1).2 τ (hs h)).2.1, w587322, inv_eq_left_inv e1] at a
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ.1 * a * φ γ⁻¹.1 - φ γ.1 * φ z * φ γ⁻¹.1 * w040329 τ * e1
      + e1 * (w040329 τ * φ γ.1 * φ z * φ γ⁻¹.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  obtain ⟨D, hD, z, hz⟩ := w047994.v817523 x
  have key := w085608 A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_)
    ⟨z, fun τ h => ?_⟩
  · have a1 : γ.1 * z = z * γ.1 := by
      have := congrArg (· * γ.1) (congrArg Subtype.val key)
      simpa only [mul_assoc, w047994.w069599, mul_one] using this
    have a2 := congrArg v886128 a1
    rw [w047994.w231131, w047994.w231131, hz, Matrix.mul_smul, Matrix.smul_mul] at a2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') a2
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have := w773239 l1 (hs h₀) (a.2 τ₀ h₀) fun e => ha (Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℝ))
      (e.trans (map_zero φ).symm)))
    rw [← w047994.v690283 (Int.castRingHom ℝ), show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ.2
    have s2 := SymplecticGroup.mem_iff.1 γ⁻¹.2
    rw [hB, hB, show (γ.1 * a.1 * γ⁻¹.1)ᵀ * J (Fin g) ℤ * (γ.1 * b.1 * γ⁻¹.1) * J (Fin g) ℤ =
      γ⁻¹.1ᵀ * (a.1ᵀ * (γ.1ᵀ * J (Fin g) ℤ * γ.1) * b.1 * (γ⁻¹.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ⁻¹.1 * _), s2]
  · choose N hN using h4
    have e : γ.1 = 1 + 4 • of N := by
      rw [← sub_eq_iff_eq_add']; ext i j; rw [hN]; simp
    have e2 : γ.1 * a.1 * γ⁻¹.1 - a.1 = 4 • ((of N * a.1 - a.1 * of N) * γ⁻¹.1) := by
      have := w047994.w842521 γ
      generalize γ⁻¹.1 = c at this ⊢
      rw [e] at this ⊢
      linear_combination (norm := noncomm_ring) a.1 * this
    refine ⟨⟨_, fun τ h => ?_⟩, Subtype.ext e2⟩
    have := (A.sub_mem (st _ a.2) a.2) τ h
    rw [e2, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this
  · rw [← w587322, hz, show toR ((D : ℚ) • x) = (D : ℝ) • toR x by ext i j; simp [toR], Matrix.mul_smul, Matrix.smul_mul, hx τ h]

section
variable {R : Type} [CommRing R]
def w415405 (g r : ℕ) (R : Type) [CommRing R] : (w613553 g × Fin r → R) ≃ₗ[R] w228282.w772616 g r R where
  toFun x := of fun p j => x (p, j)
  invFun y p := y p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem w827455 (x : w613553 g × Fin r → R) (p j) : w415405 g r R x p j = x (p, j) := rfl
theorem w079584 (A : v460876 g R) (x : w613553 g × Fin r → R) :
    w415405 g r R ((A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) *ᵥ x) = A * w415405 g r R x := by
  ext p j
  simp [w827455, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := w613553 g), Matrix.one_apply, Matrix.mul_apply, -Fintype.sum_sum_type]
theorem w204920 (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) (x : w613553 g × Fin r → R) :
    v644959 (fun j k => of fun p q => P (p, j) (q, k)) (w415405 g r R x) = w415405 g r R (P *ᵥ x) := by
  ext p j
  simp [v644959, w827455, Matrix.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := w613553 g), Matrix.mul_apply,
    single_apply, ite_and, -Fintype.sum_sum_type]
theorem w739457 (A : v460876 g R) : (-A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) = -(A ⊗ₖ 1) := by ext; simp
theorem w983621 (A B : v460876 g R) : A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * B ⊗ₖ 1 = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, mul_one]
theorem w937662 (A : v460876 g R) : (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R))ᵀ = Aᵀ ⊗ₖ 1 := by
  rw [← kroneckerMap_transpose, transpose_one]
theorem w846298 {R' : Type} [CommRing R'] (f : R →+* R') (A : v460876 g R) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = A.map f ⊗ₖ 1 := by
  ext a b; simp [Matrix.one_apply, apply_ite f]
end

theorem w408605 (l1 : v804937) (e1 : w230523.w926895) : w786714 := by
  intro g r
  obtain ⟨c, e1⟩ := e1 (w613553 g × Fin r)
  refine ⟨2 * c, fun 𝔥 B τ X hX w707706 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ w707706.1
  have w732858 : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [w983621, J_squared, w739457, one_kronecker_one]
  have w842049 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (w846298 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have w484229 : ∀ (A : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℝ) x y,
      w230523.v407895 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [w230523.v407895, w842049, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have w087246 : (w040329 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = w814766 τ ⊗ₖ 1 := by
    rw [w937662, w983621, eq_neg_of_add_eq_zero_left a2]; rfl
  have w105579 := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ w398963 𝔥, ∀ y ∈ w821985 ℝ B, Y * y ∈ w821985 ℝ B := fun Y hY y hy =>
    w810138.w954241.w590988 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : v460876 g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact w983115 ⟨⟨(w292559 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (w838420 (K := ℝ) A b).subst (motive := (· ∈ w821985 ℝ B)) (w756336 (hB A hA b hb))) y hy)
  have w987625 : ∀ Y ∈ w398963 𝔥, ∀ x ∈ (w821985 ℝ B).comap (w415405 g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (w821985 ℝ B).comap (w415405 g r ℝ).toLinearMap := fun Y hY x hx => by
    show w415405 g r ℝ _ ∈ w821985 ℝ B
    rw [w079584]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, w042049, -, w682313⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (w040329 τ ⊗ₖ 1) ((w821985 ℝ B).comap (w415405 g r ℝ).toLinearMap) X
    ⟨by rw [w937662, J_transpose, w739457], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, w732858, neg_neg]),
      by rw [w983621, a1, w739457, one_kronecker_one], fun x y => by
        rw [w484229, w484229, w087246, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 w105579.1).eq, dotProduct_comm],
      fun x hx => by rw [w230523.w142498, w484229, w087246]; simpa using w105579.dotProduct_mulVec_pos hx⟩
    ⟨w732858 ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => w983115 (w415405 g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := w047994.w004446 fun p : w613553 g × Fin r => b p.1 p.2
      have e : w230523.w011396 z = (F : ℝ) • (w415405 g r ℝ).symm (w292559 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (w756336 (K := ℝ) hb)) _ hx) (w987625 _ w707706.2.2)
  have cast : ∀ x : w228282.w772616 g r ℚ, w292559 ℝ (v644959 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      w415405 g r ℝ (w230523.w343542 P *ᵥ (w415405 g r ℝ).symm (w292559 ℝ x)) := fun x => by
    rw [show x = w415405 g r ℚ ((w415405 g r ℚ).symm x) from rfl, w204920]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => w230034 (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => w337954 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (w756336 (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (w682313 _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (w230523.w343542 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * w230523.w343542 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← w484229, w042049, w230523.v407895, w842049, mulVec_mulVec, dotProduct_comm]
  have s2 : (w292559 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * w292559 ℝ A ⊗ₖ 1) := by
    have := congrArg (w292559 ℝ) (eq_neg_of_add_eq_zero_left (w707706.2.1 A hA))
    rw [← neg_mul, w838420, w838420, ← J_transpose, w292559, w292559, w292559, transpose_map, transpose_map] at this
    rw [w937662, w983621, w983621, ← w739457, ← neg_mul, ← J_transpose, ← w796599 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have w624511 : w230523.w343542 P * (w292559 ℝ A ⊗ₖ 1 * w230523.w343542 P) = w292559 ℝ A ⊗ₖ 1 * w230523.w343542 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (w987625 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have w886459 := congrArg transpose w624511
  have w407511 := w732858 ℝ
  simp only [transpose_mul] at w886459
  have w215507 : w292559 ℝ A ⊗ₖ 1 * w230523.w343542 P = w230523.w343542 P * w292559 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize w292559 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize w230523.w343542 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(w886459 * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [w624511] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + w407511 * (a * p) - w407511 * (p * a)
  refine w337954 (K := ℝ) ?_
  rw [w838420, w838420]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := w613553 g), Matrix.one_apply, w230523.w343542, -Fintype.sum_sum_type] using
    congrFun (congrFun w215507 (p, j)) (q, k)

end w228282.w642562
