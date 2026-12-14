import P.M39382
import P.M22530

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.v074069
open Matrix w581521 w581521.L w175273.S
open w810138 (v460876 w238469 w499241 w040329 v804937 w300491)
open w228282 (v602622 w601501 w819929 w772616 w599178)
variable {n g r : ℕ} {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {τ : w300491 g} {x y : w295602 n ℝ} {a : v460876 g ℝ}

theorem w270455 {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (h : Q.PosDef) {V : Matrix ι κ ℝ} (z : V ≠ 0) :
    0 < (Vᵀ * Q * V).trace := by
  obtain ⟨j, c⟩ : ∃ j, V.col j ≠ 0 := by_contra fun c => z (Matrix.ext fun i j => congrFun (not_not.1 fun q => c ⟨j, q⟩) i)
  rw [Matrix.mul_assoc]
  exact Finset.sum_pos' (fun j _ => h.posSemidef.dotProduct_mulVec_nonneg (V.col j)) ⟨j, Finset.mem_univ j, h.dotProduct_mulVec_pos c⟩
theorem w738859 (h : w238469 a) (c : ∀ b, w238469 b → a * b = b * a) : a = 0 := w231635 fun u => by
  have j := J_squared (Fin g) ℝ
  have e := c (vecMulVec u u * J (Fin g) ℝ) (by simp [w238469, J_transpose, mul_assoc])
  have e' : a * vecMulVec u u + vecMulVec u u * aᵀ = 0 := by
    rw [w238469] at h
    linear_combination (norm := noncomm_ring) (a * vecMulVec u u + vecMulVec u u * aᵀ) * j - e * J (Fin g) ℝ - vecMulVec u u * h * J (Fin g) ℝ
  have := congrArg (fun A => u ⬝ᵥ A *ᵥ a *ᵥ u) e'
  simp only [add_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, dotProduct_mulVec u aᵀ, vecMul_transpose] at this
  have p : ∀ w : w810138.w613553 g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain q | q := mul_eq_zero.1 (show (a *ᵥ u) ⬝ᵥ (a *ᵥ u) * (u ⬝ᵥ u) = 0 by
    nlinarith [mul_nonneg (p (a *ᵥ u)) (p u), mul_self_nonneg (u ⬝ᵥ a *ᵥ u)]) <;> simp [dotProduct_self_eq_zero.1 q]
theorem w728839 (c : ℝ) (a : v460876 g ℝ) : v602622 c a (0 : w772616 g r ℝ) 0 =
    reindex (w228282.w694113 g r) (w228282.w694113 g r) (fromBlocks a 0 0 (fromBlocks (-c • 1) 0 0 (c • 1))) := by simp [v602622, w228282.w683382]
theorem w140495 {q a' : v460876 g ℝ} (e : aᵀ * q = -(q * a')) (c : ℝ) :
    (v602622 c a (0 : w772616 g r ℝ) 0)ᵀ * reindex (w228282.w694113 g r) (w228282.w694113 g r) (fromBlocks q 0 0 1) =
      -(reindex (w228282.w694113 g r) (w228282.w694113 g r) (fromBlocks q 0 0 1) * v602622 (-c) a' 0 0) := by
  simp only [w728839, transpose_submatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (w228282.w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w228282.w694113 g r).surjective j <;> simp [e]
def w844017 (ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ) (τ : w300491 g) (y : w295602 n ℝ) : Prop := τ ∈ w499241 g ∧ v857391 ρ ℝ y = v602622 0 ((2 : ℝ)⁻¹ • w040329 τ) 0 0
namespace w497977
variable (P : w497977 𝔲 D ρ)
include P
theorem v489398 {Q : v460876 (g + r) ℝ} (h : Q.PosDef) : ∃ H : w427199 n ℝ, H.PosDef ∧
    ∀ x x', (v857391 ρ ℝ x)ᵀ * Q = -(Q * v857391 ρ ℝ x') → (ad D.L ℝ x)ᵀ * H = -(H * ad D.L ℝ x') := by
  obtain ⟨H, e⟩ : ∃ H : w427199 n ℝ, ∀ u v, u ⬝ᵥ H *ᵥ v = ((v857391 ρ ℝ u)ᵀ * Q * v857391 ρ ℝ v * Q⁻¹).trace :=
    ⟨of fun i j => ((w246276 ℝ (ρ (Pi.single i 1)))ᵀ * Q * w246276 ℝ (ρ (Pi.single j 1)) * Q⁻¹).trace, fun u v => by
      simp only [w545415, transpose_sum, transpose_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, dotProduct, mulVec, of_apply,
        smul_eq_mul, mul_comm (v _)]⟩
  have s : Qᵀ = Q := h.1
  have s' : Q⁻¹ᵀ = Q⁻¹ := h.inv.1
  have i := mul_nonsing_inv Q h.det_pos.ne'.isUnit
  have i' := mul_eq_one_comm.1 i
  refine ⟨H, PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (w307637 fun u v => ?_)) fun u z => ?_,
    fun x x' q => w307637 fun u v => ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, e, e, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, s, s']
    rw [trace_mul_comm, mul_assoc _ Q]
  · let f := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := g + r) (n := g + r))
    have := LT.A.w749342 (Q := f Q) (A := f (v857391 ρ ℝ u)) (B := f (-(Q⁻¹ * (v857391 ρ ℝ u)ᵀ * Q))) (h.submatrix finSumFinEquiv.symm.injective)
      (by rw [show (f (v857391 ρ ℝ u))ᵀ = f (v857391 ρ ℝ u)ᵀ from rfl, ← map_mul, ← map_mul, ← map_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, i,
        one_mul]) fun c => z (P.w555403 ((f.map_eq_zero_iff.1 c).trans (map_zero _).symm))
    rw [← map_mul, show ∀ A, (f A).trace = A.trace from fun A => Equiv.sum_comp finSumFinEquiv.symm fun i => A i i, mul_neg, trace_neg,
      neg_neg_iff_pos, mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc] at this
    rwa [star_trivial, e]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, e, e, P.w743970, P.w743970,
      eq_neg_iff_add_eq_zero, ← trace_add, ← sub_eq_zero.2 (trace_mul_comm ((v857391 ρ ℝ u)ᵀ * Q * v857391 ρ ℝ v * Q⁻¹) (v857391 ρ ℝ x)ᵀ), ← trace_sub,
      transpose_sub, transpose_mul, transpose_mul]
    generalize (v857391 ρ ℝ u)ᵀ = U, (v857391 ρ ℝ x)ᵀ = X, Q⁻¹ = Q' at *
    refine congrArg trace ?_
    linear_combination (norm := noncomm_ring) U * q * v857391 ρ ℝ v * Q' - U * Q * v857391 ρ ℝ v * (Q' * q * Q' - Q' * X * i - i' * v857391 ρ ℝ x' * Q')
theorem v451400 (M : w819929) (l : v804937) (h : w844017 ρ τ y) : v229830 D y := by
  obtain ⟨w838305, xs, w555256, -⟩ := (l g).1 τ h.1
  have e := h.2
  rw [w810138.w814766] at w555256
  generalize w040329 τ = X at w838305 xs w555256 e
  have w351761 : ∀ {κ : Type} (B : Matrix (w810138.w613553 g) κ ℝ), X * (X * B) = -B := fun B => by
    rw [← Matrix.mul_assoc, w838305, Matrix.neg_mul, Matrix.one_mul]
  have w277002 : ∀ {x c a v S}, v857391 ρ ℝ x = v602622 c a v S →
      v857391 ρ ℝ (ad D.L ℝ y *ᵥ x) = v602622 0 ((2 : ℝ)⁻¹ • (X * a - a * X)) ((2 : ℝ)⁻¹ • (X * v)) 0 := fun q => by
    rw [P.w252014 M e q]; simp [w601501, smul_sub]
  have w456816 : ∀ {x c a}, v857391 ρ ℝ x = v602622 c a 0 0 → v857391 ρ ℝ (w178655 D.L y *ᵥ x) = v602622 c (-(X * a * X)) 0 0 := fun q => by
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, w277002 (w277002 q), q, w651891 M,
      w659188 M, w108492 M]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, w351761, w838305]
    exact ⟨by simp, by rw [mul_neg_one]; module, by simp, by simp⟩
  have w253539 := (P.w586492 M).2 ⟨_, _, e⟩
  refine ⟨w253539, fun x m => ?_, ⟨fun i => ∑ j, w246276 ℝ (ρ (Pi.single i 1)) (w228282.w694113 g r (.inr (.inl j))) (w228282.w694113 g r (.inr (.inr j))),
    fun v m => ?_⟩, fun s m => P.w555403 ?_⟩
  · obtain ⟨c, a, q⟩ := (P.w586492 M).1 m
    refine ⟨P.w555403 ?_, fun x0 k => ?_⟩
    · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, map_neg, w277002 (w277002 (w277002 q)), w277002 q, w891512 M,
        w108492 M]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, w351761, w838305, mul_neg, neg_mul, mul_one]
      exact ⟨by simp, by module, by simp, by simp⟩
    obtain ⟨H, hp, ha⟩ := P.v489398 (Q := reindex (w228282.w694113 g r) (w228282.w694113 g r) (fromBlocks (-(J (Fin g) ℝ * X)) 0 0 1)) (PosDef.submatrix
      (PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.2 ⟨w555256.1, by simp, by simp, isHermitian_one⟩) fun u z => by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        by_cases c : u ∘ Sum.inl = 0
        · simpa [c] using PosDef.one.dotProduct_mulVec_pos (x := u ∘ Sum.inr) fun d => z (funext (Sum.rec (congrFun c) (congrFun d)))
        · exact add_pos_of_pos_of_nonneg (w555256.dotProduct_mulVec_pos c) (PosDef.one.posSemidef.dotProduct_mulVec_nonneg _))
      (w228282.w694113 g r).symm.injective)
    have w537118 := (P.v657442 M q).1
    obtain ⟨z, rfl, q'⟩ : ∃ z, x = z - c • v508012 ℝ D.w ∧ v857391 ρ ℝ z = v602622 0 a 0 0 := ⟨x + c • v508012 ℝ D.w, by simp, by
      rw [map_add, map_smul, q, P.w641249 M, w651891 M, w659188 M]; simp⟩
    have a1 := ha z (w178655 D.L y *ᵥ z) (by
      rw [q', w456816 q']
      simpa using w140495 (r := r) (a' := -(X * a * X)) (by
        rw [w238469] at w537118; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * w838305 * a * X - w537118 * X) 0)
    have a2 := ha (v508012 ℝ D.w) (-v508012 ℝ D.w) (by
      rw [map_neg, P.w641249 M, w891512 M]; simpa using w140495 (r := r) (a := 0) (a' := 0) (by simp) (-1))
    have t : ∀ u, (w178655 D.L y *ᵥ u) ⬝ᵥ w825663 D.L ℝ *ᵥ v508012 ℝ D.w = u ⬝ᵥ w825663 D.L ℝ *ᵥ v508012 ℝ D.w := fun u => by
      rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, w368693, smul_zero, add_zero]
    have w456038 : z ⬝ᵥ w825663 D.L ℝ *ᵥ v508012 ℝ D.w = 0 := by
      have u := hp.det_pos.ne'.isUnit
      have := t z
      rw [w891079 z, ← trace_transpose, transpose_mul, ← mul_nonsing_inv_cancel_right H (_ * _) u, mul_assoc _ _ H, a1, mul_neg,
        ← mul_assoc, a2, w846479, mul_neg, neg_neg, neg_mul, trace_neg, mul_assoc H, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u,
        ← w891079, w198395 (v508012 ℝ D.w), t] at this
      linarith
    have w475049 : c * (v508012 ℝ D.w ⬝ᵥ w825663 D.L ℝ *ᵥ v508012 ℝ D.w) = 0 := by simpa [w456038] using k
    have w731930 : w178655 D.L y *ᵥ v508012 ℝ D.w = v508012 ℝ D.w := P.w555403 (by rw [w456816 (P.w641249 M), P.w641249 M]; simp)
    have := LT.A.w749342 hp a1 fun c0 => x0 (by
      obtain rfl : a = 0 := w738859 w537118 fun b hb => by
        obtain ⟨u, p⟩ := P.w069986 M 0 hb 0 isSymm_zero
        have := P.w252014 M q' p
        rw [c0, zero_mulVec, map_zero, ← w315849 M, w108492 M] at this
        exact sub_eq_zero.1 this.2.1.symm
      refine P.w555403 (q.trans (.trans ((w108492 M).2 ⟨(mul_eq_zero.1 w475049).symm.imp_left fun w303567 => ?_, rfl, rfl, rfl⟩)
        ((w315849 M).trans (map_zero _).symm)))
      obtain ⟨u, p⟩ := P.w069986 M (0 : ℝ) w728920 0 isSymm_one
      have := P.w252014 M (P.w641249 M) p
      rw [show ad D.L ℝ (v508012 ℝ D.w) = 0 from by_contra fun c1 => (LT.A.w749342 hp a2 c1).ne (by
        rw [← w891079, mulVec_neg, dotProduct_neg, w303567, neg_zero]), zero_mulVec, map_zero, ← w315849 M, w108492 M] at this
      exact by_contra fun w575353 => by simpa [w601501] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero w575353⟩) ⟨0, Nat.pos_of_ne_zero w575353⟩)
    rw [← w891079] at this
    change _ ⬝ᵥ (_ * w178655 D.L y) *ᵥ _ < 0
    rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, w731930, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, k, sub_dotProduct,
      smul_dotProduct, w198395 (v508012 ℝ D.w), t, w456038]
    simpa using this
  · obtain ⟨V, q⟩ := (P.v321794 M).1 m
    refine ⟨P.w555403 ?_, fun v0 => ?_⟩
    · rw [smul_mulVec, pow_two, ← mulVec_mulVec, map_smul, map_neg, w277002 (w277002 q), q, w891512 M, w651891 M, w108492 M]
      exact ⟨by simp, by simp, by rw [Matrix.mul_smul, w351761]; module, by simp⟩
    have := w270455 w555256 (V := V) fun c => v0 (P.w555403 (by rw [q, c, w315849 M, map_zero]))
    refine this.trans_eq (.trans ?_ (?_ : ∑ j, v857391 ρ ℝ (ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v) (w228282.w694113 g r (.inr (.inl j)))
      (w228282.w694113 g r (.inr (.inr j))) = _))
    · simp only [P.w252014 M q (w277002 q), w199592]
      refine congrArg trace ?_
      simp only [w601501, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Vᵀ,
        eq_neg_of_add_eq_zero_left xs, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
      module
    · simp only [w545415, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_comm])
  · obtain ⟨S, q⟩ := (P.v113116 M).1 m
    rw [w277002 q, map_zero, ← w315849 M]; simp
end w497977
end w175273.v074069
