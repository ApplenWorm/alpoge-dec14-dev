import P.M40100
import P.M69575
import P.M63081
import P.M68913

namespace w595962.v240081.w860681

open w242173.K Matrix
open scoped ComplexOrder

private theorem w072605 {g : ℕ} {κ : Type} [Fintype κ] (H : Matrix (Fin g) (Fin g) ℂ)
    (P : Matrix (Fin g) κ ℂ) (x y : κ → ℝ) :
    (w239205.T.v229546 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im =
      y ⬝ᵥ (Pᴴ * H * P).map Complex.im *ᵥ x := by
  have hs : star (fun i => (y i : ℂ)) = fun i => (y i : ℂ) := funext fun i => by simp
  rw [w239205.T.v229546, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

theorem w479152 {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : w239205.T.v885827 Λ) {H : Matrix (Fin g) (Fin g) ℂ}
    (pos : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (w239205.T.v229546 H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (k : ℕ), w421579 Ω ∧ N.det ≠ 0 ∧ k ≠ 0 ∧
      (∀ a, N *ᵥ w443008 Ω a ∈ Λ → ∃ l, a = w502884 l) ∧ (∀ l, N *ᵥ w443008 Ω (k • w502884 l) ∈ Λ) ∧
      ∀ a b, (w239205.T.v229546 H (N *ᵥ w443008 Ω a) (N *ᵥ w443008 Ω b)).im = sym a b := by
  have := hΛ.1
  obtain ⟨P, j, hj, mem⟩ := w412611 Λ hΛ.2
  have basis (a : v589840 g) : P *ᵥ (fun i => ((Pi.single a (1 : ℝ) : v589840 g → ℝ) i : ℂ)) ∈ Λ :=
    (mem _).2 ⟨Pi.single a 1, congrArg _ (funext fun i => by by_cases h : i = a <;> simp [h])⟩
  choose D hD using fun a b => int _ (basis a) _ (basis b)
  let E : Matrix (v589840 g) (v589840 g) ℤ := of D
  have hE (x y : v589840 g → ℝ) :
      x ⬝ᵥ E.map ((↑) : ℤ → ℝ) *ᵥ y = (w239205.T.v229546 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im := by
    have e : E.map ((↑) : ℤ → ℝ) = ((Pᴴ * H * P).map Complex.im)ᵀ := by
      ext a b
      have := hD a b
      rw [w072605] at this
      simpa [E, mulVec_single_one, transpose_apply] using this.symm
    rw [w072605, e, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have alt : Eᵀ = -E := by
    ext a b
    have := hD b a
    rw [w239205.T.w987175.w814679 pos.1, Complex.conj_im, hD a b] at this
    simp only [transpose_apply, neg_apply, E, of_apply]
    exact_mod_cast this.symm
  have w537968 (x : v589840 g → ℝ) :
      (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • (P *ᵥ fun i => (x i : ℂ)) := by
    rw [← smul_mulVec, ← hj.1, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  have w618255 (x y : v589840 g → ℝ) : x ⬝ᵥ (jᵀ * E.map ((↑) : ℤ → ℝ)) *ᵥ y =
      (w239205.T.v229546 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hE, w537968]
    simp [w239205.T.v229546, mulVec_smul, dotProduct_smul]
  have w795422 (z y : Fin g → ℂ) : (w239205.T.v229546 H y z).re = (w239205.T.v229546 H z y).re := by
    rw [w239205.T.w987175.w814679 pos.1, Complex.conj_re]
  have w836540 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x x0 => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := w618255 (Pi.single b 1) (Pi.single a 1)
      rw [w795422, ← w618255] at this
      simpa [mulVec_single_one, transpose_apply] using this
    · rw [star_trivial, w618255]
      have z : (P *ᵥ fun i => (x i : ℂ)) ≠ 0 := fun h => x0 (hj.2.1 (h.trans ((mulVec_zero P).symm.trans (congrArg _ (funext fun i => by simp)))))
      exact (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 pos).2 z)).1
  obtain ⟨Ω, N, C, w976298, hN, hP, hC⟩ := w756920 hj alt w836540
  have det := w836540.det_pos.ne'
  have cast (X : Matrix (v589840 g) (v589840 g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have w835966 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨Q, hper⟩ := w976298.w867373
  let T : (v589840 g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ w443008 Ω (T x) = P *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, w443008]
    congr 3 <;> exact funext fun i => by simp [T, w040329, mulVec, dotProduct]
  have w119982 (m : v589840 g → ℤ) : T (fun i => m i) = w502884 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, w502884, mulVec, dotProduct]
  have w271788 : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let φ : V (Fin g) →+ (Fin g → ℂ) := N.mulVecLin.toAddMonoidHom.comp Q.toLinearEquiv.toAddMonoidHom
  have hφ (a) : φ a = N *ᵥ w443008 Ω a := by rw [← hper]; rfl
  have w511979 (m : v589840 g → ℤ) : N *ᵥ w443008 Ω (T fun i => m i) ∈ Λ := by
    rw [hT]
    exact (mem _).2 ⟨m, by simp⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have w069986 : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 w835966)).isUnit))
  refine ⟨Ω, N, C.det.natAbs, w976298, hN, Int.natAbs_ne_zero.2 w835966, fun a ha => ?_, fun l => ?_, fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (mem _).1 ha
    refine ⟨_, (Q.injective ?_).trans (w119982 m)⟩
    rw [hper]
    exact w271788 (by rw [hm, hT]; simp)
  · have h := w511979 (C.adjugate *ᵥ Sum.elim l.1 l.2)
    rw [w119982, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      show w502884 _ = C.det • w502884 l by ext <;> simp [w502884], ← hφ, map_zsmul] at h
    rw [← hφ, map_nsmul]
    rcases Int.natAbs_eq C.det with e | e
    · rwa [e, natCast_zsmul] at h
    · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h
  · obtain ⟨x, rfl⟩ := w069986 a
    obtain ⟨y, rfl⟩ := w069986 b
    rw [hT, hT, hsym, hE]

end w595962.v240081.w860681
