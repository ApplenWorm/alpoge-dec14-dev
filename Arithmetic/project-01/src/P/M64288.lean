import P.M10557
import P.M71594

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem v151862 {U : Matrix ν ν ℤ} (hU : IsUnit U.det) : ∃ U', U * U' = 1 ∧ U' * U = 1 :=
  ⟨U⁻¹, mul_nonsing_inv U hU, nonsing_inv_mul U hU⟩

private theorem w956449 {R : Type} [CommRing R] {U U' : Matrix ν ν ℤ} (h : U * U' = 1) :
    U.map ((↑) : ℤ → R) * U'.map (↑) = 1 := by
  have h1 := map_mul (Int.castRingHom R).mapMatrix U U'
  rw [h, map_one] at h1
  exact h1.symm

omit [DecidableEq ν] in
private theorem w565318 {R : Type} [CommRing R] (U : Matrix ν ν ℤ) (l : ν → ℤ) :
    (fun i => ((U *ᵥ l) i : R)) = U.map (↑) *ᵥ fun i => (l i : R) := by
  funext i
  simp [mulVec, dotProduct]

omit [DecidableEq ν] in
private theorem w063438 (U : Matrix ν ν ℤ) (x : ν → ℝ) : w040329 (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ w040329 x := by
  funext i
  simp [w040329, mulVec, dotProduct]

private theorem w190130 {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 := fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
  have h : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
    · have : f p.swap = f p := by
        simp only [f, Prod.fst_swap, Prod.snd_swap, hS.apply p.1 p.2]
        obtain h | h := eq_or_ne p.1 p.2
        · simp only [h]
        · rw [ite_eq_right h, ite_eq_right h.symm]
          ring
      rw [this, CharTwo.add_self_eq_zero]
    · have h : p.2 = p.1 := congrArg Prod.fst e
      simp only [f, h, ite_true]
      generalize (l p.1 : ZMod 2) = x
      generalize (S p.1 p.1 : ZMod 2) = y
      revert x y
      decide
  rw [← ZMod.intCast_eq_zero_iff_even, ← h, Fintype.sum_prod_type]
  simp [f, dotProduct, mulVec, Finset.mul_sum]

omit [Fintype ν] [DecidableEq ν] in
theorem w368538 (h : w421579 Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) : w421579 (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem w974912 (h : w421579 Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) : w421579 ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := v151862 hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, w956449 h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem w793610 (h : w421579 Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, w421579 W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, w368538 h hS.neg, ?_⟩
  ext i j
  simp

theorem w272194 (h : w421579 Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, w421579 W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := v151862 hU
  refine ⟨_, w974912 h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, w956449 h2, transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem w866868 {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : v818345 ν, ∀ Ω : Matrix ν ν ℂ, w421579 Ω → T.w643928 Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : v818345 ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      w755921 := (0, -S.diag)
      w127640 := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [w502884, R, mulVec, dotProduct])⟩
      w014816 := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (w502884 l).2 i + (R *ᵥ (w502884 l).1) i = _
        simp [w502884, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [sym, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, w443008 (Ω + S.map (↑)) (T.map a) = w443008 Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ w040329 a.1 + w040329 (a.2 - R *ᵥ a.1) = Ω *ᵥ w040329 a.1 + w040329 a.2
    rw [sub_eq_add_neg, w523211, w972734, w063438, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : w443008 (Ω + S.map (↑)) (v422919 2 T.w755921) = -d := by
    funext i
    simp [w443008, v422919, T, w502884, w040329, d, mulVec, dotProduct, div_eq_inv_mul]
  have h2 : (T.map a + v422919 2 T.w755921).1 = a.1 := by
    funext i
    simp [v422919, T, w502884]
  have h3 : ((sym (v422919 2 T.w755921) (T.map a) : ℝ) : ℂ) = w040329 a.1 ⬝ᵥ d := by
    simp [sym, v422919, T, w502884, w040329, d, dotProduct, div_eq_inv_mul, mul_comm]
  have h4 : v384309 (Ω + S.map (↑)) (w443008 Ω a + -d) = v384309 Ω (w443008 Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := w190130 hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i => (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have w911673 : 2 • d = fun i => (S i i : ℂ) := funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [w911673]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (ex (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← w347996 k, ← w340837, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, v159054, w385834, w385834, w479325, hper, h1, h2, h3, h4, ← mul_assoc, ← w340837]
  congr 2
  simp

theorem w756514 {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : v818345 ν, ∀ Ω : Matrix ν ν ℂ, w421579 Ω → T.w643928 Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
  obtain ⟨U', h1, h2⟩ := v151862 hU
  let R : Matrix ν ν ℝ := U.map (↑)
  let R' : Matrix ν ν ℝ := U'.map (↑)
  have h3 : R * R' = 1 := w956449 h1
  have h4 : R' * R = 1 := w956449 h2
  let T : v818345 ν :=
    { map :=
        { toFun := fun a => (R' *ᵥ a.1, Rᵀ *ᵥ a.2)
          invFun := fun a => (R *ᵥ a.1, R'ᵀ *ᵥ a.2)
          map_add' := fun a b => Prod.ext (mulVec_add ..) (mulVec_add ..)
          map_smul' := fun c a => Prod.ext (mulVec_smul ..) (mulVec_smul ..)
          left_inv := fun a => by simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      w755921 := 0
      w127640 := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2), Prod.ext (w565318 U' l.1).symm (w565318 Uᵀ l.2).symm⟩
      w014816 := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2), Prod.ext (w565318 U l.1).symm (w565318 U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, sym, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, w443008 ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) = (U.map (↑))ᵀ *ᵥ w443008 Ω a := fun a => by
    change _ *ᵥ w040329 (R' *ᵥ a.1) + w040329 (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [w063438, w063438, mulVec_mulVec, Matrix.mul_assoc, w956449 h1, Matrix.mul_one, w443008, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : v422919 2 T.w755921 = 0 := by
      ext i <;> simp [v422919, T, w502884]
    have w911673 : w040329 (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ w443008 Ω a = w040329 a.1 ⬝ᵥ w443008 Ω a := by
      change w040329 (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [w063438, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, w956449 h1, one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : v384309 ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ w443008 Ω a) = v384309 Ω (w443008 Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = ex ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [w565318, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add, dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, v159054, h5, add_zero, w385834, w385834, hper, w911673, h7]
    simp [sym, w340790]

end w595962
