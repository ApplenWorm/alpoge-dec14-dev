import P.M88224
import P.M40100

namespace w595962

open w242173.K Matrix w807688

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {g q : ℕ} (F : w683817 A e g)

private theorem w836993.w175013 {P : Matrix (Fin g) (v589840 g) ℂ} {j B C : Matrix (v589840 g) (v589840 g) ℝ} (h : w836993 P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i => congrFun₂ e i v)) u

private theorem w188754 (B C : Matrix (v589840 g) (v589840 g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)

private theorem w688178 (B C : Matrix (v589840 g) (v589840 g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem w200013 (C : Matrix (v589840 g) (v589840 g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem w127447 (C : Matrix (v589840 g) (v589840 g) ℤ) : (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [w688178, w688178, transpose_map]

private theorem w730182 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (v589840 g) (v589840 g) ℤ}
    (hP : N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.w154870.2.1 (by
  have cast (x : v589840 g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem w098006 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (v589840 g) (v589840 g) ℤ}
    (hP : N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.w232148 Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (v589840 g → ℝ) ≃ₗ[ℝ] V (Fin g) := (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (w730182 F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) : T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, w443008]
    congr 3 <;> exact funext fun i => by simp [hT, w040329, mulVec, dotProduct]
  · ext <;> simp [hT, w502884, mulVec, dotProduct]
  · rw [w127447, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem w925087 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w443008 Ω (w502884 l) = w382696 Ω *ᵥ fun i => ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, w443008]
  congr 2

theorem w683817.w789526 {Γ} (X : v748001 g q (w300491 A (e.comp (algebraMap K w340002))) Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ w443008 X.Ω a)) :
    ∃ T E, F.w232148 X.Ω N T E ∧ w223412 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.w499241.w867373
  obtain ⟨j, hj, w596128⟩ := w974556 X.w499241
  have first (u : v589840 g) : ∃ c : v589840 g → ℤ, N *ᵥ (w382696 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ w443008 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, w925087 X.Ω l ▸ e⟩
  have second (u : v589840 g) : ∃ d : v589840 g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * w382696 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : v589840 g → ℤ) ∘ Sum.inl, (Pi.single u 1 : v589840 g → ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, w925087, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * w382696 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ : ∃ C : Matrix (v589840 g) (v589840 g) ℤ, N * (w382696 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (v589840 g) (v589840 g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * w382696 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (v589840 g) (v589840 g) ℝ} (h : N * (w382696 X.Ω * B.map ((↑) : ℝ → ℂ)) =
      N * (w382696 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.w175013 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (v589840 g) (v589840 g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have w359147 : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, w688178, w188754, w200013, w200013, ← Matrix.mul_assoc (w382696 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have w671894 : D * C = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.w154870.w175013 (by
    dsimp only
    rw [scalar, w688178, w188754, w200013, w200013, ← Matrix.mul_assoc, hD, Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [w188754, w188754, w200013, ← Matrix.mul_assoc (w382696 _), ← Matrix.mul_assoc, hC,
      F.w154870.1, ← Matrix.mul_assoc (w382696 _), hj.1, Matrix.smul_mul, Matrix.mul_smul, hC])
  obtain ⟨T, hT⟩ := w098006 F hC
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero)) le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, w596128.alternating, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  · have := w596128.positive.conjTranspose_mul_mul_same (w730182 F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul, mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← w127447] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, w359147, transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared, neg_neg, mul_one, w671894,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem w683817.w868534 {E : Matrix (v589840 g) (v589840 g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : ∃ Ω N T, w421579 Ω ∧ N.det ≠ 0 ∧ F.w232148 Ω N T E := by
  obtain ⟨Ω, N, C, w976298, hN, hP, rfl⟩ := w756920 F.w154870 alt pos
  obtain ⟨T, hT⟩ := w098006 F hP
  exact ⟨Ω, N, T, w976298, hN, hT⟩

end w595962
