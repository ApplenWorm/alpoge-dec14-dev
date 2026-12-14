import P.M13913

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Complex
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : IntermediateField ℚ ℂ} {r n : ℕ}

theorem w330254 (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ ∀ x, x ∈ F ↔ x ∈ E ∧ star x = x :=
  ⟨E ⊓ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange, .of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left), fun _ => and_congr_right' (conj_eq_iff_real.trans (exists_congr fun _ => eq_comm)).symm⟩
theorem w768470 (s : ∀ a ∈ E, star a ∈ E) {σ : ℂ ≃+* ℂ} (h : ∀ a ∈ E, star a = a → σ a = a) :
    (∀ a ∈ E, σ a = a) ∨ ∀ a ∈ E, σ a = star a := by
  have k : ∀ a ∈ E, σ (star a) = a + star a - σ a := fun a m => by
    rw [← h _ (add_mem m (s a m)) (by simp [add_comm]), map_add]; ring
  have w475049 : ∀ a ∈ E, ∀ b ∈ E, (σ a - a) * (σ b - star b) + (σ a - star a) * (σ b - b) = 0 := fun a m b m' => by
    have := k _ (mul_mem m (s b m'))
    rw [star_mul', star_star, map_mul, map_mul, k a m, k b m'] at this
    linear_combination -this
  refine or_iff_not_imp_left.2 fun q b m' => ?_
  push Not at q
  obtain ⟨a, m, q⟩ := q
  have u : σ a - star a = 0 := (mul_eq_zero.1 (by linear_combination w475049 a m a m / 2)).resolve_left (sub_ne_zero.2 q)
  exact sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination w475049 a m b m' - (σ b - b) * u)).resolve_left (sub_ne_zero.2 q))
theorem w237233 (W : Submodule ℂ (Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)) (b : ∀ x ∈ W, ∀ y ∈ W, x * y - y * x ∈ W)
    (a : ∀ i : Fin r, single i.castSucc i.succ 1 ∈ W ∧ single i.succ i.castSucc 1 ∈ W) {M} (t : trace M = 0) : M ∈ W := by
  have k : ∀ q p, p < q → single p q 1 ∈ W ∧ single q p 1 ∈ W := fun q => by
    induction q using Fin.induction with
    | zero => simp
    | succ i ih =>
      intro p l
      obtain rfl | c := (Fin.le_castSucc_iff.2 l).eq_or_lt
      · exact a i
      · exact ⟨by simpa [single_mul_single_of_ne _ _ _ _ l.ne'] using b _ (ih p c).1 _ (a i).1,
          by simpa [single_mul_single_of_ne _ _ _ _ l.ne] using b _ (a i).2 _ (ih p c).2⟩
  have k' : ∀ p q, single p q 1 - (if p = q then single 0 0 1 else 0) ∈ W := fun p q => by
    obtain c | rfl | c := lt_trichotomy p q
    · simpa [c.ne] using (k q p c).1
    · obtain rfl | c := (Fin.zero_le p).eq_or_lt
      · simp
      · simpa using b _ (k p 0 c).2 _ (k p 0 c).1
    · simpa [c.ne'] using (k p q c).2
  convert sum_mem fun p (_ : p ∈ Finset.univ) => sum_mem fun q (_ : q ∈ Finset.univ) => W.smul_mem (M p q) (k' p q)
  simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_smul,
    show ∑ p, M p p = 0 from t, zero_smul, sub_zero]
  simpa using matrix_eq_sum_single M
omit [DecidableEq ι] in
theorem w819771 {X Y : Matrix ι ι ℂ} {w : ι → ℝ} (a : ∀ p, 0 < w p) (b : ∀ p q, w p * Y p q = -star (X q p) * w q) :
    0 ≤ -(X * Y).trace.re ∧ (X ≠ 0 → 0 < -(X * Y).trace.re) := by
  have e : -(X * Y).trace.re = ∑ q, ∑ p, normSq (X q p) * (w q / w p) := by
    simp only [trace, diag, mul_apply, re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← neg_re, ← ofReal_re (_ * _), eq_div_of_mul_eq (ofReal_ne_zero.2 (a p).ne') ((mul_comm _ _).trans (b p q))]
    push_cast
    rw [← mul_conj, star_def]; congr 1; ring
  have k := fun q p => mul_nonneg (normSq_nonneg (X q p)) (div_pos (a q) (a p)).le
  rw [e]
  refine ⟨Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ => k q p, fun z => ?_⟩
  obtain ⟨q, z⟩ := Function.ne_iff.1 z
  obtain ⟨p, z⟩ := Function.ne_iff.1 z
  exact Finset.sum_pos' (fun q _ => Finset.sum_nonneg fun p _ => k q p) ⟨q, Finset.mem_univ q, Finset.sum_pos' (fun p _ => k q p)
    ⟨p, Finset.mem_univ p, mul_pos (normSq_pos.2 z) (div_pos (a q) (a p))⟩⟩
def v696560 (i : Fin r) : Fin (r + 1) → ℤ := Pi.single i.castSucc 1 - Pi.single i.succ 1
theorem w691516 (i j : Fin r) : v696560 j i.castSucc - v696560 j i.succ = CartanMatrix.A r i j := by
  simp only [v696560, Pi.sub_apply, Pi.single_apply, CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega
theorem w666811 (i : Fin r) : single i.castSucc i.succ 1 * single i.succ i.castSucc 1 - single i.succ i.castSucc 1 *
    single i.castSucc i.succ 1 = diagonal fun p => (v696560 i p : ℂ) := by
  rw [single_mul_single_same, single_mul_single_same, ← diagonal_single, ← diagonal_single, diagonal_sub]
  simp [v696560, Pi.single_apply]
theorem w786513 (d : ι → ℂ) (p q : ι) : diagonal d * single p q 1 - single p q 1 * diagonal d = (d p - d q) • single p q (1 : ℂ) := by
  ext a b
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply]
  split_ifs with c
  · simp [c]
  · simp
theorem w722946 : (CartanMatrix.A r).PosDef := by
  have e : CartanMatrix.A r = of v696560 * (of v696560)ᴴ := Matrix.ext fun i j => by
    rw [← w691516]; exact ((sub_dotProduct _ _ (v696560 j)).trans (by simp)).symm
  refine e ▸ PosDef.mul_conjTranspose_self _ (vecMul_injective_iff.2 (Fintype.linearIndependent_iff.2 fun c q i => ?_))
  have k : ∀ j, v696560 j ⬝ᵥ (fun p => if p ≤ i.castSucc then 1 else 0) = if j = i then 1 else 0 := fun j => by
    simp only [v696560, sub_dotProduct, single_dotProduct, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  simpa [sum_dotProduct, k, -zsmul_eq_mul] using congrArg (· ⬝ᵥ fun p => if p ≤ i.castSucc then 1 else 0) q
theorem w093579 (S : Set (Fin r)) (a : S.Nonempty) (b : ∀ i ∈ S, ∀ j, CartanMatrix.A r i j ≠ 0 → j ∈ S) : S = Set.univ := by
  obtain ⟨i, m⟩ := a
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  have k : ∀ j, j ∈ S ↔ 0 ∈ S := Fin.induction .rfl fun j ih => Iff.trans ⟨fun q => b _ q _ (by
    simp [CartanMatrix.A, Fin.ext_iff]), fun q => b _ q _ (by simp [CartanMatrix.A, Fin.ext_iff])⟩ ih
  exact Set.eq_univ_of_forall fun j => (k j).2 ((k i).1 m)

variable (E) in
def w592866 (h : ι → ℂ) : LieSubalgebra ℚ (Matrix ι ι ℂ) where
  carrier := {M | (∀ p q, M p q ∈ E) ∧ M.trace = 0 ∧ Mᴴ * diagonal h + diagonal h * M = 0}
  add_mem' a b := ⟨fun p q => add_mem (a.1 p q) (b.1 p q), by rw [trace_add, a.2.1, b.2.1, add_zero], by
    rw [conjTranspose_add]; linear_combination (norm := noncomm_ring) a.2.2 + b.2.2⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, by simp⟩
  smul_mem' c M a := ⟨fun p q => E.smul_mem (a.1 p q), by rw [trace_smul, a.2.1, smul_zero], by
    rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, ← smul_add, a.2.2, smul_zero]⟩
  lie_mem' {M N} a b := ⟨fun p q => sub_mem (sum_mem fun _ _ => mul_mem (a.1 _ _) (b.1 _ _)) (sum_mem fun _ _ =>
    mul_mem (b.1 _ _) (a.1 _ _)), by rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self], by
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
    linear_combination (norm := noncomm_ring) Nᴴ * a.2.2 - Mᴴ * b.2.2 + a.2.2 * N - b.2.2 * M⟩
variable {h : ι → ℂ}
instance [FiniteDimensional ℚ E] : FiniteDimensional ℚ (w592866 E h) :=
  .of_injective (V₂ := ι → ι → E) ⟨⟨fun M p q => ⟨M.1 p q, M.2.1 p q⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun _ _ e =>
    Subtype.ext (Matrix.ext fun p q => congrArg Subtype.val (congrFun₂ e p q))
variable (e : w592866 E h ≃ₗ[ℚ] Fin n → ℚ)
def w980156 : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ := Fintype.linearCombination ℂ fun k => (e.symm (Pi.single k 1)).1
theorem w162223 (x : Fin n → ℚ) : w980156 e (Rat.cast ∘ x) = (e.symm x).1 := by
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [w980156, Fintype.linearCombination_apply, Rat.cast_smul_eq_qsmul]
theorem w161236 (x : Fin n → ℂ) : (w980156 e x).trace = 0 ∧ (w980156 e x)ᴴ * diagonal h + diagonal h * w980156 e (star x) = 0 := by
  simp only [w980156, Fintype.linearCombination_apply, trace_sum, trace_smul, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, Pi.star_apply, ← smul_add, (e.symm _).2.2, smul_zero,
    Finset.sum_const_zero, and_self]
variable (K : w032377 E)
include K
theorem w988363 (x : Fin n → ℂ) (z : ∀ σ : ℂ ≃+* ℂ, w980156 e (σ ∘ x) = 0) : x = 0 :=
  K.inj (B := fun k (p : ι × ι) => (e.symm (Pi.single k 1)).1 p.1 p.2) (fun k p => (e.symm _).2.1 _ _) (fun c q =>
    e.symm.map_eq_zero_iff.1 (Subtype.ext ((w162223 e c).symm.trans (Matrix.ext fun a b => by
      simpa [w980156, Fintype.linearCombination_apply, Matrix.sum_apply] using q (a, b))))) fun t p => by
    simpa [w980156, Fintype.linearCombination_apply, Matrix.sum_apply] using congrArg (K.s t) (congrFun₂ (z (K.s t).symm) p.1 p.2)
theorem w325723 (w706241 : ∃ a ∈ E, a.im ≠ 0) (s : ∀ a ∈ E, star a ∈ E) (hm : ∀ p, h p ∈ E ∧ star (h p) = h p) (h0 : ∀ p, h p ≠ 0)
    {M : Matrix ι ι ℂ} (m : ∀ p q, M p q ∈ E) (t : M.trace = 0) : ∃ x : Fin n → ℂ, (∀ k, x k ∈ E) ∧ w980156 e x = M ∧
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ E, star a = a → σ a = a) ∨ w980156 e (σ ∘ x) = 0) ∧
      ∀ u : M ∈ w592866 E h, ∑ t, K.s t ∘ x = (2 : ℂ) • Rat.cast ∘ e ⟨M, u⟩ := by
  let N : Matrix ι ι ℂ := of fun p q => -star (M q p) * h q / h p
  let X : Fin K.d → w592866 E h := fun k => ⟨K.a k • M + star (K.a k) • N, fun p q => add_mem (mul_mem (K.mem k).1 (m p q))
    (mul_mem (s _ (K.mem k).1) (div_mem (mul_mem (neg_mem (s _ (m q p))) (hm q).1) (hm p).1)), by
      rw [trace_add, trace_smul, trace_smul, t, show N.trace = -star M.trace by simp [N, trace, neg_div, h0], t]; simp,
    Matrix.ext fun p q => by
      simp only [N, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
        star_add, star_mul', star_div₀, star_neg, star_star, hm, Matrix.zero_apply]
      field_simp [h0]; ring⟩
  have g : ∀ σ : ℂ ≃+* ℂ, σ ∘ ∑ k, K.b k • Rat.cast ∘ e (X k) = ∑ k, σ (K.b k) • Rat.cast ∘ e (X k) := fun σ => by
    ext; simp
  have v : ∀ c : _ → ℂ, ∑ k, c k • (X k).1 = (∑ k, c k * K.a k) • M + star (∑ k, star (c k) * K.a k) • N := fun c => by
    simp only [X, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul, star_sum, star_mul', star_star]
  have w : ∀ σ : ℂ ≃+* ℂ, w980156 e (σ ∘ ∑ k, K.b k • Rat.cast ∘ e (X k)) = _ := fun σ => by
    simp only [g, map_sum, map_smul, w162223, e.symm_apply_apply, v]
    exact congrArg₂ (fun a b => a • M + star b • N) (K.symm.v011996 σ) (K.symm.v011996 (σ.trans starRingAut))
  refine ⟨∑ k, K.b k • Rat.cast ∘ e (X k), fun l => ?_, (w (RingEquiv.refl ℂ)).trans ?_, fun σ => or_iff_not_imp_left.2 fun q => ?_,
    fun u => ?_⟩
  · rw [Finset.sum_apply]; exact sum_mem fun k _ => mul_mem (K.mem k).2 (SubfieldClass.ratCast_mem E _)
  · obtain ⟨a, m, i⟩ := w706241
    rw [if_pos (by simp), if_neg fun q => i (conj_eq_iff_im.1 (q a m))]; simp
  · rw [w, if_neg fun y => q fun a m _ => y a m, if_neg fun y => q fun a m b => star_injective ((y a m).trans b.symm)]; simp
  · obtain ⟨q, a, b⟩ := K.exp E.one_mem
    have y : ∑ k, q k • X k = (2 : ℚ) • ⟨M, u⟩ := Subtype.ext (by
      have := v fun k => q k
      rw [show N = M from Matrix.ext fun p q => (div_eq_iff (h0 p)).2 (by
        have := congrFun₂ u.2.2 p q
        rw [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, Matrix.zero_apply] at this
        linear_combination -this)] at this
      simpa [b, two_smul, Rat.cast_smul_eq_qsmul] using this)
    simp only [map_one, mul_one] at a
    simp only [g]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, a]
    ext l
    have := congrArg (fun z => ((e z l : ℚ) : ℂ)) y
    rw [map_smul] at this
    simpa using this
omit K
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
theorem w427422 [Nonempty κ] (o : τ ≃ ι × κ) : ∃ Φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix τ τ ℂ, (∀ M, Φ M = 0 → M = 0) ∧
    (∀ d, Φ (diagonal d) = diagonal fun j => d (o j).1) ∧ ∀ M, (M.trace = 0 → (Φ M).trace = 0) ∧ Φ Mᴴ = (Φ M)ᴴ ∧
      (∀ σ : ℂ ≃+* ℂ, Φ (M.map σ) = (Φ M).map σ) ∧ ((∀ p q, M p q ∈ E) → ∀ p q, Φ M p q ∈ E) := by
  refine ⟨AlgHom.ofLinearMap ⟨⟨fun M => (blockDiagonal fun _ : κ => M).submatrix o o, fun M N => congrArg (submatrix · o o)
    (blockDiagonal_add (fun _ => M) fun _ => N)⟩, fun c M => congrArg (submatrix · o o) (blockDiagonal_smul c fun _ => M)⟩
    ((congrArg (submatrix · o o) blockDiagonal_one).trans (submatrix_one_equiv o)) fun M N =>
    (congrArg (submatrix · o o) (blockDiagonal_mul (fun _ => M) fun _ => N)).trans (submatrix_mul_equiv _ _ _ o _).symm,
    fun M z => Matrix.ext fun p q => ?_, fun d => (congrArg (submatrix · o o) (blockDiagonal_diagonal fun _ => d)).trans
    (submatrix_diagonal_equiv _ o), fun M => ⟨fun t => (o.sum_comp fun j => blockDiagonal (fun _ : κ => M) j j).trans
    ((trace_blockDiagonal _).trans (by simp [t])), congrArg (submatrix · o o) (blockDiagonal_conjTranspose fun _ => M).symm,
    fun σ => congrArg (submatrix · o o) (blockDiagonal_map (fun _ => M) σ (map_zero σ)).symm, fun m p q => ?_⟩⟩
  · simpa using congrFun₂ (show (blockDiagonal fun _ : κ => M).submatrix o o = 0 from z)
      (o.symm (p, Classical.arbitrary κ)) (o.symm (q, Classical.arbitrary κ))
  · change ite _ _ _ ∈ E
    split_ifs; exacts [m _ _, zero_mem _]
theorem w443571 {M : Matrix ι ι ℂ} (t : M.trace = 0) (c : ∀ p q, p ≠ q → M * single p q 1 - single p q 1 * M = 0) : M = 0 := by
  obtain ⟨a, rfl⟩ := mem_range_scalar_of_commute_single (M := M) fun p q n => (sub_eq_zero.1 (c p q n)).symm
  ext p q
  have : Nonempty ι := ⟨p⟩
  rw [show a = 0 by simpa using t, map_zero]
theorem w157588 {Q : Matrix ι ι ℚ} (p : (Q.map (Rat.cast : ℚ → ℝ)).PosDef) : ∃ (z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ) (T : Matrix ι ι ℂ),
    zᵀ * J ι ℚ + J ι ℚ * z = 0 ∧ (∀ X, Xᵀ * Q + Q * X = 0 → z * fromBlocks X 0 0 (-Xᵀ) = fromBlocks X 0 0 (-Xᵀ) * z) ∧
    (T.IsSymm ∧ (T.map im).PosDef) ∧
    (z.map (Rat.cast : ℚ → ℝ)).map ofReal * fromRows T (1 : Matrix ι ι ℂ) = I • fromRows T (1 : Matrix ι ι ℂ) := by
  let ψ : Matrix ι ι ℚ →+* _ := (Rat.castHom ℝ).mapMatrix
  have s : Qᵀ = Q := map_injective Rat.cast_injective p.1
  have i := mul_nonsing_inv Q (Ne.isUnit fun z => p.det_pos.ne' (((Rat.castHom ℝ).map_det Q).symm.trans (by simp [z])))
  have s' : Q⁻¹ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, s]
  have q : (ψ Q)⁻¹.PosDef := p.inv
  rw [inv_eq_right_inv (B := ψ Q⁻¹) ((map_mul ψ _ _).symm.trans (by rw [i, map_one]))] at q
  generalize Q⁻¹ = Y at i s' q
  have i' := mul_eq_one_comm.1 i
  refine ⟨fromBlocks 0 (-Y) Q 0, I • (ψ Y).map ofReal, by
    simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, s, s'], fun X a => ?_,
    ⟨((IsSymm.map s' _).map _).smul _, by convert q; ext; simp⟩, ?_⟩
  · simp only [fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    congr 1
    · linear_combination (norm := noncomm_ring) Y * a * Y - Y * Xᵀ * i - i' * X * Y
    · linear_combination (norm := noncomm_ring) a
  · have := congrArg ((Rat.castHom ℂ).mapMatrix) i
    rw [map_mul, map_one] at this
    rw [fromBlocks_map, fromBlocks_map, fromBlocks_mul_fromRows, Matrix.mul_smul (Matrix.map (Q.map _) _)]
    ext (_ | _) _
    · simp [ψ, ← mul_assoc]
    · simp [ψ, ← this, mul_apply]
theorem w991054 (X : Matrix ι ι ℚ) : (fromBlocks X 0 0 (-Xᵀ))ᵀ * J ι ℚ + J ι ℚ * fromBlocks X 0 0 (-Xᵀ) = 0 := by
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem w827787 {X Y : Matrix ι ι ℚ} {c : κ → ℚ} {Z : κ → Matrix ι ι ℚ} (h : X * Y - Y * X = ∑ k, c k • Z k) :
    fromBlocks X 0 0 (-Xᵀ) * fromBlocks Y 0 0 (-Yᵀ) - fromBlocks Y 0 0 (-Yᵀ) * fromBlocks X 0 0 (-Xᵀ) =
      ∑ k, c k • fromBlocks (Z k) 0 0 (-(Z k)ᵀ) := by
  simp only [fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add, neg_mul_neg, ← transpose_mul]
  ext (p | p) (q | q)
  · simpa [Matrix.sum_apply] using congrFun₂ h p q
  · simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply]
  · simpa [Matrix.sum_apply, -transpose_mul] using congrArg Neg.neg (congrFun₂ h q p)
end w581521.LT.M
