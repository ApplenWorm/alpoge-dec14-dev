import P.M10297
import P.M26914
import P.M87177
import P.M80916

namespace w595962

open Matrix w826873 RealInnerProductSpace w823596

open private w867373 from P.M26914

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j U U' V : Matrix κ κ ℝ} {E E' a b : Matrix κ κ ℤ} {k : ℕ}

private abbrev v936903 : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem w097526 (ha : a ∈ w731685 j) (E : Matrix κ κ ℤ) :
    jᵀ * v936903 (aᵀ * E) = (v936903 a)ᵀ * (jᵀ * v936903 E) := by
  rw [map_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, show j * v936903 a = v936903 a * j from (w396606.2 ha).symm,
    transpose_mul]
  rfl

private theorem w888987 (h : w223412 j E k) (X : Matrix κ κ ℤ) : ∃ b, E * b = k • X := by
  obtain ⟨D, hD⟩ := h.exponent
  refine ⟨-Dᵀ * X, ?_⟩
  rw [← mul_assoc, mul_neg, ← neg_mul, ← h.alternating, ← transpose_mul, hD, transpose_smul, transpose_one,
    smul_mul_assoc, one_mul]

open scoped MatrixOrder in
private theorem w188078 (h : w223412 j E k) : ∃ U, IsUnit U ∧ jᵀ * v936903 E = Uᵀ * U :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive

private theorem w267438 (hU : jᵀ * v936903 E = Uᵀ * U) (hU' : jᵀ * v936903 E' = U'ᵀ * U') (hV : U * V = 1)
    (ha : a ∈ w731685 j) (hb : E * b = k • (aᵀ * E')) : U * v936903 b = k • ((U' * v936903 a * V)ᵀ * U') := by
  have e := congrArg (fun X => Vᵀ * (jᵀ * v936903 X)) hb
  simp only [map_nsmul, mul_smul_comm, w097526 ha, hU'] at e
  rw [map_mul, ← mul_assoc jᵀ, hU, ← mul_assoc, ← mul_assoc, ← transpose_mul, hV, transpose_one, one_mul] at e
  simp only [e, transpose_mul, mul_assoc]

omit [DecidableEq κ] in
private theorem w442406 {c : ℝ} (h : (V * Vᵀ).trace ≤ c) (U : Matrix κ κ ℝ) :
    (c • (Uᵀ * U) - (V * U)ᵀ * (V * U)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, mul_assoc]) fun z => ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, dotProduct_mulVec z, vecMul_transpose, vecMul_transpose, ← mulVec_mulVec, sub_nonneg]
  generalize U *ᵥ z = y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)))
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul Finset.univ (fun i => ∑ _l, _),
    ← sq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem w317330 (hU : jᵀ * v936903 E = Uᵀ * U) (hU' : jᵀ * v936903 E' = U'ᵀ * U') (hV : U * V = 1)
    (k₀ : k ≠ 0) (ha : a ∈ w731685 j) {c t : ℕ} (ht : Fintype.card κ ≤ t)
    (h : (k • (U' * v936903 a * V) * (k • (U' * v936903 a * V))ᵀ).trace ≤
      c * (k • (U * v936903 1 * V) * (k • (U * v936903 1 * V))ᵀ).trace) :
    (jᵀ * ((c * t) • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef := by
  rw [show ∀ X : Matrix κ κ ℤ, X.map ((↑) : ℤ → ℝ) = v936903 X from fun _ => rfl]
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  rw [map_one, mul_one, hV] at h
  generalize hW : U' * v936903 a * V = W at h
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul, transpose_one, mul_one, trace_one] at h
  simp only [nsmul_eq_mul, mul_le_mul_iff_right₀ k₁] at h
  have e : W * U = U' * v936903 a := by rw [← hW, mul_assoc, mul_eq_one_comm.1 hV, mul_one]
  have key := w442406 (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) c.cast_nonneg)) U
  rw [e, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, transpose_mul, ← mul_assoc, mul_assoc _ U'ᵀ] at key
  rwa [map_sub, map_nsmul, mul_sub, mul_smul_comm, hU, map_mul, ← mul_assoc, w097526 ha, hU']

private theorem w758301 {R : Subring (Matrix κ κ ℤ)} (le : R ≤ w731685 j) (h : w223412 j E k)
    (h' : w223412 j E' k) (k₀ : k ≠ 0) (hU : jᵀ * v936903 E = Uᵀ * U) (hU' : jᵀ * v936903 E' = U'ᵀ * U')
    (unit : IsUnit U') (hV : U * V = 1) (closed : ∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R)
    (dual : ∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = k * φ a)
    {e : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ)} (inner : ∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace)
    {ι : R →+ EuclideanSpace ℝ (κ × κ)} (hι : ∀ a, ι a = e (k • (U' * v936903 a * V))) :
    w722111 ι (k ^ 4) := by
  have value (x y : R) (b) (hb : E * b = k • (y.1ᵀ * E')) : ⟪ι x, ι y⟫ = (k * (x.1 * b).trace : ℤ) := by
    rw [hι, hι, inner, smul_mul_assoc, trace_smul, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc,
      transpose_smul, smul_mul_assoc, ← w267438 hU hU' hV (le y.2) hb, ← mul_assoc V, mul_eq_one_comm.1 hV, one_mul,
      ← map_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact congrArg _ (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨(injective_iff_map_eq_zero ι).2 fun a ha => ?_, fun x y => ?_, fun φ => ?_⟩
  · rw [hι, e.map_eq_zero_iff, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 k₀),
      (IsUnit.of_mul_eq_one_right U hV).mul_left_eq_zero, unit.mul_right_eq_zero] at ha
    exact Subtype.ext (map_injective Int.cast_injective (ha.trans (map_zero v936903).symm))
  · exact (w888987 h _).elim fun b hb => ⟨_, value x y b hb⟩
  obtain ⟨b, hb⟩ := dual φ
  obtain ⟨y, hy⟩ := w888987 h' (b.1ᵀ * E)
  refine ⟨⟨y, closed _ (nsmul_mem b.2 k) y (by rw [hy, transpose_smul, smul_mul_assoc])⟩, fun x => ?_⟩
  rw [value x _ (k • k • b.1) (by
    have t := congrArg transpose hy
    rw [transpose_mul, transpose_smul, transpose_mul, transpose_transpose, h.alternating, h'.alternating, mul_neg,
      neg_mul, smul_neg, neg_inj] at t
    rw [t, mul_smul_comm, mul_smul_comm]), mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, hb]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end

private theorem w401496 {R : Type} [Ring R] [Module.IsTorsionFree ℤ R] {u : R ≃+ R} {k n r : ℕ} (h : k * n ≠ 0)
    {x : Fin r → R} (span : ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i) (one : ∀ i, u (k • x i) = u 1 * k • x i)
    (m : R) : u m = u 1 * m := by
  obtain ⟨c, hc⟩ := span m
  refine smul_right_injective R (r := ((k * n : ℕ) : ℤ)) (Nat.cast_ne_zero.2 h) ?_
  simp only [natCast_zsmul, ← map_nsmul, ← mul_smul_comm, mul_smul, hc, Finset.smul_sum, smul_comm k (c _), map_sum,
    map_zsmul, one, Finset.mul_sum]

def w885375 (t : ℕ) : ℕ := t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * w532063 (t * t))

private theorem w450022 : Computable w885375 :=
  have s : Computable fun t : ℕ => t * t := w686899.mul .id .id
  have f : Computable fun t : ℕ => t.factorial ^ 4 := w686899.pow (w686899.v038148 .id) (.const 4)
  have c : Computable fun t : ℕ => w532063 (t * t) := w637368.comp s
  w686899.add (w686899.add s s) (w686899.add f (w686899.mul f c))

def w043057 (t : ℕ) : ℕ := w719075 (w885375 t) * t

theorem w677829 : Computable w043057 :=
  have h : Computable fun t => w719075 (w885375 t) := w538304.comp w450022
  w686899.mul h .id

theorem w567236 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (R : Subring (Matrix κ κ ℤ)) (E E' : Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t → R ≤ w731685 j →
    w223412 j E t.factorial → w223412 j E' t.factorial →
    (∀ a ∈ R, ∀ b, E * b = aᵀ * E → b ∈ R) → (∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R) →
    (∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = t.factorial * φ a) →
    ∃ u ∈ R, IsUnit u ∧ (jᵀ * (w043057 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ _ _ j R E E' t hκ le h h' closed closed' dual
  unfold w043057
  have k₀ := t.factorial_ne_zero
  generalize hk : t.factorial = k at *
  obtain ⟨e, inner, norm⟩ := w867373 κ
  obtain ⟨U, unit, hU⟩ := w188078 h
  obtain ⟨U', unit', hU'⟩ := w188078 h'
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 unit
  let ρ (X : Matrix κ κ ℝ) : R →+ Matrix κ κ ℝ := .mk' (fun a => k • (X * v936903 a * V)) fun a b => by
    rw [Subring.coe_add, map_add, mul_add, add_mul, smul_add]
  obtain ⟨ι, hι⟩ : ∃ ι : Matrix κ κ ℝ → R →+ EuclideanSpace ℝ (κ × κ), ∀ X a, ι X a = e (k • (X * v936903 a * V)) :=
    ⟨fun X => e.toAddEquiv.toAddMonoidHom.comp (ρ X), fun _ _ => rfl⟩
  have emb := w758301 le h h k₀ hU hU unit hV closed dual inner (hι U)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (κ × κ)) ≤ t * t := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    gcongr
  obtain ⟨r, hr, x, basis, n, n₀, span⟩ := emb.w124169 (pow_ne_zero 4 k₀) dim
  choose y hy using fun i => w888987 h ((x i).1ᵀ * E)
  let w : Fin r ⊕ Fin r → R := Sum.elim (fun i => k • x i) fun i =>
    ⟨y i, closed _ (nsmul_mem (x i).2 k) _ (by rw [hy, transpose_smul, smul_mul_assoc])⟩
  have left (i) : U * v936903 (w (.inl i)) * V = k • (U * v936903 (x i) * V) := by
    rw [show (w (.inl i)).1 = k • (x i).1 from rfl, map_nsmul, mul_smul_comm, smul_mul_assoc]
  have right (i) : U * v936903 (w (.inr i)) * V = (U * v936903 (w (.inl i)) * V)ᵀ := by
    rw [left, show (w (.inr i)).1 = y i from rfl, w267438 hU hU hV (le (x i).2) (hy i), smul_mul_assoc, mul_assoc, hV,
      mul_one, transpose_smul]
  have star (a) : U * v936903 (w a.swap) * V = (U * v936903 (w a) * V)ᵀ := by
    rcases a with i | i
    exacts [right i, by rw [right, transpose_transpose]; rfl]
  have small (a) : ‖e (U * v936903 (w a) * V)‖ ≤ w885375 t := by
    have s (i) : ‖e (U * v936903 (w (.inl i)) * V)‖ ≤ w885375 t := by
      rw [left, ← hι]
      exact (basis.short i).trans (Nat.cast_le.2 (hk ▸ le_add_left le_add_self))
    rcases a with i | i
    · exact s i
    · refine le_of_eq_of_le ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (s i)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner, inner, right, transpose_transpose,
        trace_mul_comm]
  have act (X a) (m : R) : ι X (m * w a) = e.conj (LinearMap.mulRight ℝ (U * v936903 (w a) * V)) (ι X m) := by
    simp only [hι, LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, Subring.coe_mul, map_mul,
      smul_mul_assoc, mul_assoc]
    rw [← mul_assoc V U, hV', one_mul]
  have : Module.Finite ℤ R := .of_injective R.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  have : Module.IsTorsionFree ℤ R :=
    Function.Injective.moduleIsTorsionFree R.subtype Subtype.val_injective fun _ _ => map_zsmul R.subtype _ _
  obtain ⟨u, comm, bound⟩ := w919589 R _ _ (fun a => AddMonoidHom.mulRight (w a)) _ Sum.swap (ι U) (ι U') _
    (w885375 t)
    (dim.trans (le_add_right le_self_add)) (by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact le_add_right (add_le_add hr hr)) (pow_ne_zero 4 k₀) (hk ▸ le_add_left le_self_add) emb
    (w758301 le h h' k₀ hU hU' unit' hV closed' dual inner (hι U')) (act U) (act U')
    (fun a p q => by
      obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, inner, star]
      rw [transpose_mul q, transpose_transpose, mul_assoc p])
    fun a p => by
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, mul_comm]
      exact (norm _ _).trans (mul_le_mul_of_nonneg_left (small a) (norm_nonneg _))
  have mul := w401496 (u := u) (mul_ne_zero k₀ n₀) span
    fun i => (congrArg u (one_mul _)).symm.trans (comm (.inl i) 1)
  generalize w719075 (w885375 t) = c at bound
  refine ⟨u 1, (u 1).2,
    .of_mul_eq_one (u.symm 1).1 (congrArg Subtype.val ((mul _).symm.trans (u.apply_symm_apply 1))), ?_⟩
  have key := bound 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hι, hι, inner, inner] at key
  exact w317330 hU hU' hV k₀ (le (u 1).2) hκ key

end w595962
