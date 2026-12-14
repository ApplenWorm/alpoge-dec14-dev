import P.M81994

set_option autoImplicit false
noncomputable section
namespace w175273.v074069
open Matrix Complex w581521
open w810138 (v460876 w300491 w613553 w805591 w073643 w238469)
section
variable {n G N : ℕ} {L : w148367 n} {φ : w295602 n ℂ →ₗ[ℂ] v460876 G ℂ} {T T' : w300491 G} {μ : w295602 n ℂ}

theorem w958999 {a b : Type} [Fintype a] [DecidableEq a] {A B : Matrix a b ℂ} (h : ∀ x, x ᵥ* A = x ᵥ* B) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single i 1)) j
theorem v237699 (ψ : w295602 n ℂ →ₗ[ℂ] w295602 N ℂ) (x : w295602 n ℂ) : x ᵥ* (of fun i => ψ (Pi.single i 1)) = ψ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext j; simp [vecMul, dotProduct]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
omit [Fintype a] [DecidableEq a] in
theorem w939683 {A : E → Matrix a b ℂ} {B : E → Matrix b c ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (h' : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (i j) : AnalyticAt ℂ (fun z => (A z * B z) i j) x := by
  simp only [mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem w980181 {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) : AnalyticAt ℂ (fun z => (A z).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem w498219 {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) (o : (A x).det ≠ 0) (i j) :
    AnalyticAt ℂ (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine ((w980181 h).inv o).mul (w980181 fun k l => ?_)
  by_cases e : k = j
  · simp only [updateRow_apply, ite_eq_left e]; exact analyticAt_const
  · simp only [updateRow_apply, ite_eq_right e]; exact h k l
omit [DecidableEq a] in
theorem w654384 {F : a → b → ℂ} (i j) : AnalyticAt ℂ (fun z : a → b → ℂ => z i j) F :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : b => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : a => b → ℂ) i)).analyticAt F
end
theorem w354640 (X : v460876 G ℂ) (T : Fin G → Fin G → ℂ) (a b) :
    AnalyticAt ℂ (fun T : Fin G → Fin G → ℂ => (w805591 (of T) * X * w073643 (of T)) a b) T := by
  refine w939683 (A := fun T => w805591 (of T) * X) (B := fun T => w073643 (of T))
    (w939683 (A := fun T => w805591 (of T)) (B := fun _ => X) ?_ fun _ _ => analyticAt_const) ?_ a b
  · rintro a (b | b)
    · simp only [w805591, fromCols_apply_inl]; exact analyticAt_const
    · simp only [w805591, fromCols_apply_inr]; exact (w654384 a b).neg
  · rintro (a | a) b
    · simp only [w073643, fromRows_apply_inl, of_apply]; exact w654384 a b
    · simp only [w073643, fromRows_apply_inr]; exact analyticAt_const

theorem w825177 (h : T.IsSymm) : (w073643 T)ᵀ * J (Fin G) ℂ = w805591 T := by
  rw [w073643, w805591, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem w522976 (T : w300491 G) : w805591 T * w073643 T = 0 := by rw [w805591, w073643, fromCols_mul_fromRows]; simp
theorem w108337 {b : Type} {Z : Matrix (w613553 G) b ℂ} (h : w805591 T * Z = 0) : Z = w073643 T * Z.toRows₂ := by
  rw [← fromRows_toRows Z, w805591, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [w073643, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem w700119 {b : Type} {Z : Matrix b (w613553 G) ℂ} (h : Z * w073643 T = 0) : Z = Z.toCols₁ * w805591 T := by
  rw [← fromCols_toCols Z, w073643, fromCols_mul_fromRows, Matrix.mul_one] at h
  rw [w805591, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h, fromCols_toCols]
theorem w007203 (T : w300491 G) : fromCols (0 : w300491 G) (1 : w300491 G) * w073643 T = 1 := by rw [w073643, fromCols_mul_fromRows]; simp
theorem w460078 {X : v460876 G ℂ} (h : w238469 X) : Xᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * X) := eq_neg_of_add_eq_zero_left h

def ev (φ : w295602 n ℂ →ₗ[ℂ] v460876 G ℂ) (T : w300491 G) : w295602 n ℂ →ₗ[ℂ] w300491 G where
  toFun x := w805591 T * φ x * w073643 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem w362701 (x : w295602 n ℂ) : ev φ T x = w805591 T * φ x * w073643 T := rfl
theorem w308115 {x : w295602 n ℂ} {a b d : w300491 G} (h : φ x = fromBlocks a b 0 d) : ev φ T x = a * T + (b - T * d) := by
  rw [w362701, h, w805591, w073643, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
structure w765278 (L : w148367 n) (φ : w295602 n ℂ →ₗ[ℂ] v460876 G ℂ) : Prop where
  inj : Function.Injective φ
  sp : ∀ x, w238469 (φ x)
  w059037 : ∀ x y, φ (ad L ℂ x *ᵥ y) = φ x * φ y - φ y * φ x
  tr : ∀ S : w300491 G, S.IsSymm → ∃ x, φ x = fromBlocks 0 S 0 0
  h : ∃ x, φ x = fromBlocks 1 0 0 (-1)
def w161820 (φ : w295602 n ℂ →ₗ[ℂ] v460876 G ℂ) (T : w300491 G) (μ : w295602 n ℂ) : Prop := T.IsSymm ∧ φ μ * w073643 T = (2 : ℂ)⁻¹ • w073643 T
namespace w765278
variable (R : w765278 L φ)
include R
theorem sym (h : T.IsSymm) (x : w295602 n ℂ) : (ev φ T x).IsSymm := by
  rw [IsSymm, w362701, ← w825177 h, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc (φ x)ᵀ, w460078 (R.sp x), Matrix.neg_mul, neg_neg]
  simp only [Matrix.mul_assoc]
variable (h : w161820 φ T μ)
include h
theorem w620623 : w805591 T * φ μ = -((2 : ℂ)⁻¹ • w805591 T) := by
  rw [← w825177 h.1, Matrix.mul_assoc, ← neg_neg (J _ _ * φ μ), ← w460078 (R.sp μ), Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul,
    h.2, transpose_smul, Matrix.smul_mul]
theorem w055082 (x : w295602 n ℂ) : ev φ T (ad L ℂ μ *ᵥ x) = -ev φ T x := by
  rw [w362701, w362701, R.w059037, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, R.w620623 h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (φ μ),
    h.2, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module
theorem v569334 {x : w295602 n ℂ} (e : ev φ T x = 0) : ad L ℂ μ *ᵥ ad L ℂ μ *ᵥ x = ad L ℂ μ *ᵥ x := by
  have a := w108337 (T := T) (Z := 1 + (φ μ + φ μ)) (by
    rw [Matrix.mul_add, Matrix.mul_add, R.w620623 h, Matrix.mul_one]; module)
  have b := w700119 (T := T) (Z := 1 - (φ μ + φ μ)) (by
    rw [Matrix.sub_mul, Matrix.add_mul, h.2, Matrix.one_mul]; module)
  have c : ∀ X : v460876 G ℂ, w805591 T * X * w073643 T = 0 → (1 - (φ μ + φ μ)) * X * (1 + (φ μ + φ μ)) = 0 := fun X e => by
    rw [a, b, ← Matrix.mul_assoc, Matrix.mul_assoc _ (w805591 T), Matrix.mul_assoc _ _ (w073643 T), e, Matrix.mul_zero, Matrix.zero_mul]
  have c1 := c 1 (by rw [Matrix.mul_one, w522976])
  have c2 := c _ e
  refine R.inj (smul_right_injective _ (by norm_num : (2 + 2 : ℂ) ≠ 0) ?_)
  simp only [R.w059037, add_smul, two_smul]
  linear_combination (norm := noncomm_ring) 2 * c2 - c1 * φ x - φ x * c1
theorem v933488 : LinearMap.ker (ev φ T) = LinearMap.range (ad L ℂ μ + 1).mulVecLin := by
  refine le_antisymm (fun x e => ?_) ?_
  · refine ⟨x - (2 : ℂ)⁻¹ • ad L ℂ μ *ᵥ x, ?_⟩
    rw [mulVecLin_apply, add_mulVec, one_mulVec, mulVec_sub, mulVec_smul, R.v569334 h e]; module
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, map_add, R.w055082 h, neg_add_cancel]
theorem w370625 (S : w300491 G) : S ∈ LinearMap.range (ev φ T) ↔ S.IsSymm :=
  ⟨by rintro ⟨x, rfl⟩; exact R.sym h.1 x, fun s => (R.tr S s).imp fun x e => by simp [w308115 e]⟩
theorem w978243 (e : N = n - (ad L ℂ μ + 1).rank) : ∃ (l : w300491 G →ₗ[ℂ] w295602 N ℂ) (l' : w295602 N ℂ →ₗ[ℂ] w300491 G),
    (∀ w, l (l' w) = w ∧ (l' w).IsSymm) ∧ ∀ S : w300491 G, S.IsSymm → l' (l S) = S := by
  have k := (ev φ T).finrank_range_add_finrank_ker
  rw [R.v933488 h, Module.finrank_fin_fun] at k
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (ev φ T)) (n := N) ((Nat.eq_sub_of_add_eq k).trans e.symm)
  obtain ⟨l, q⟩ := ((LinearMap.range (ev φ T)).subtype ∘ₗ b.equivFun.symm.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.equivFun.symm.injective))
  refine ⟨l, _, fun w => ⟨LinearMap.congr_fun q w, (R.w370625 h _).1 (b.equivFun.symm w).2⟩, fun S s => ?_⟩
  obtain ⟨w, e⟩ := b.equivFun.symm.surjective ⟨S, (R.w370625 h S).2 s⟩
  obtain rfl : (b.equivFun.symm w).1 = S := congrArg Subtype.val e
  exact congrArg (fun z => (b.equivFun.symm z).1) (LinearMap.congr_fun q w)
omit h
theorem w676138 {l : w300491 G →ₗ[ℂ] w295602 N ℂ} {l' : w295602 N ℂ →ₗ[ℂ] w300491 G} (q : ∀ w, l (l' w) = w ∧ (l' w).IsSymm)
    (q' : ∀ S : w300491 G, S.IsSymm → l' (l S) = S) :
    ∃ (B : w300491 G → Fin n → Fin N → ℂ) (t : (Fin n → Fin N → ℂ) → Fin G → Fin G → ℂ),
      Differentiable ℂ (fun T : Fin G → Fin G → ℂ => B (of T)) ∧ (∀ F, (of (t F)).IsSymm) ∧ ∀ T μ, w161820 φ T μ →
        ((ad L ℂ μ)ᵀ * of (B T) = -of (B T) ∧ (of (B T)).rank = N) ∧
        (∀ F, (ad L ℂ μ)ᵀ * of F = -of F → (of F).rank = N → of (t F) = T ∧ AnalyticAt ℂ t F) ∧
        ∀ (p : v460876 G ℂ) (a : w427199 n ℂ) T', pᵀ * J (Fin G) ℂ * p = J (Fin G) ℂ → (∀ x, φ (a *ᵥ x) * p = p * φ x) → w161820 φ T' (a *ᵥ μ) →
          ∃ d : w300491 G, p * w073643 T = w073643 T' * d ∧ d.det ≠ 0 ∧
            aᵀ * of (B T') * (of fun i => l (dᵀ * l' (Pi.single i 1) * d)) = of (B T) := by
  choose A eA using fun j : Fin N => R.tr _ (q (Pi.single j 1)).2
  obtain ⟨η, eη⟩ := R.h
  have vA : ∀ T w, ev φ T (w ᵥ* of A) = l' w := fun T w => LinearMap.congr_fun
    ((Pi.basisFun ℂ (Fin N)).ext (f₁ := ev φ T ∘ₗ (of A).vecMulLinear) (f₂ := l') fun j => by
      have : (of A).row j = A j := rfl
      simp [this, w308115 (eA j)]) w
  have w617146 : ∀ T x, x ᵥ* (of fun i => l (ev φ T (Pi.single i 1))) = l (ev φ T x) := fun T x => v237699 (l ∘ₗ ev φ T) x
  refine ⟨fun T i => l (ev φ T (Pi.single i 1)), fun F => l' (((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)),
    differentiable_pi.2 fun i T => ?_, fun F => (q _).2, fun T μ h => ⟨⟨w958999 fun x => ?_, ?_⟩, fun F e k => ?_, fun p a T' s c h' => ?_⟩⟩
  · exact (((LinearMap.toContinuousLinearMap (l ∘ₗ (ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp
      (f := fun T : Fin G → Fin G → ℂ => fun a b => (w805591 (of T) * φ (Pi.single i 1) * w073643 (of T)) a b)
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => w354640 _ T a b)).differentiableAt
  · rw [← vecMul_vecMul, vecMul_transpose, vecMul_neg, w617146, w617146, R.w055082 h, map_neg]
  · refine le_antisymm (rank_le_width _) ?_
    have : of A * (of fun i => l (ev φ T (Pi.single i 1))) = 1 := w958999 fun w => by
      rw [← vecMul_vecMul, w617146, vA, vecMul_one, (q w).1]
    have k := rank_mul_le_right (of A) (of fun i => l (ev φ T (Pi.single i 1)))
    rwa [this, rank_one, Fintype.card_fin] at k
  · have f : of F = (of fun i => l (ev φ T (Pi.single i 1))) * (of A * of F) := w958999 fun x => by
      obtain ⟨z, u⟩ := (R.v933488 h).le (show ev φ T (x - l (ev φ T x) ᵥ* of A) = 0 by
        rw [map_sub, vA, q' _ (R.sym h.1 x), sub_self])
      rw [← vecMul_vecMul, ← vecMul_vecMul, w617146, ← sub_eq_zero, ← sub_vecMul, ← u, mulVecLin_apply, ← vecMul_transpose,
        vecMul_vecMul, transpose_add, Matrix.add_mul, e, transpose_one, Matrix.one_mul, neg_add_cancel, vecMul_zero]
    have o : (of A * of F).det ≠ 0 := fun o => by
      obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 o
      have u := (of F).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, ← Matrix.rank, k, add_eq_left, Submodule.finrank_eq_zero] at u
      exact v0 ((LinearMap.ker_eq_bot'.1 u) v (by rw [mulVecLin_apply, f, ← mulVec_mulVec, v1, mulVec_zero]))
    refine ⟨?_, ((LinearMap.toContinuousLinearMap ((ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ l')).analyticAt _).comp
      (f := fun F : Fin n → Fin N → ℂ => ((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)) (analyticAt_pi_iff.2 fun j =>
        Finset.analyticAt_fun_sum (f := fun i (F : Fin n → Fin N → ℂ) => ((2 : ℂ)⁻¹ • η) i * (of F * (of A * of F)⁻¹) i j) Finset.univ fun i _ =>
          analyticAt_const.mul (w939683 (A := fun F => of F) w654384
          (w498219 (A := fun F => of A * of F) (w939683 (B := fun F => of F) (fun _ _ => analyticAt_const) w654384) o) i j))⟩
    show l' (_ ᵥ* (of F * _)) = T
    nth_rw 1 [f]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit o), Matrix.mul_one, w617146, q' _ (R.sym h.1 _), map_smul, w308115 eη,
      one_mul, mul_neg, mul_one]
    module
  · have z : w805591 T' * (p * w073643 T) = 0 := by
      have u : w805591 T' * (φ (a *ᵥ μ) * p) * w073643 T = w805591 T' * (p * φ μ) * w073643 T := by rw [c]
      rw [← Matrix.mul_assoc, R.w620623 h', Matrix.mul_assoc (w805591 T'), Matrix.mul_assoc p, h.2, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, neg_eq_iff_add_eq_zero, ← add_smul] at u
      exact (smul_eq_zero_iff_right (by norm_num)).1 u
    obtain ⟨d, e⟩ : ∃ d, p * w073643 T = w073643 T' * d := ⟨_, w108337 z⟩
    refine ⟨d, e, (isUnit_det_of_left_inverse
      (B := fromCols (0 : w300491 G) (1 : w300491 G) * (-J (Fin G) ℂ * (pᵀ * J (Fin G) ℂ)) * w073643 T') ?_).ne_zero, w958999 fun x => ?_⟩
    · rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ p, Matrix.mul_assoc _ _ p, s, neg_mul, J_squared, neg_neg,
        Matrix.mul_one, w007203]
    · rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, w617146, w617146]
      refine (v237699 (l ∘ₗ LinearMap.mulLeftRight ℂ (dᵀ, d) ∘ₗ l') _).trans (congrArg l ?_)
      show dᵀ * l' _ * d = _
      rw [q' _ (R.sym h'.1 _), w362701, w362701, ← w825177 h.1, ← w825177 h'.1]
      calc _ = (w073643 T' * d)ᵀ * J (Fin G) ℂ * φ (a *ᵥ x) * (w073643 T' * d) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = (w073643 T)ᵀ * (pᵀ * J (Fin G) ℂ * (φ (a *ᵥ x) * p)) * w073643 T := by simp only [← e, transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [c, ← Matrix.mul_assoc _ p, s, ← Matrix.mul_assoc]
end w765278

section
open w228282 (v918804 low v394629 v602622)
variable {g r : ℕ}
theorem w062694 {S : w300491 r} (h : S.IsSymm) : ∑ i, ∑ j, (S i j / 2) • (single i j 1 + single j i 1 : w300491 r) = S := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, ite_and, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [h.apply a b]; ring
theorem w727084 (S : w300491 r) : v602622 0 0 (0 : w228282.w772616 g r ℂ) S = fromBlocks 0 (v394629 g S) 0 0 := by
  ext a b
  obtain ⟨a, rfl⟩ := (w228282.w694113 g r).surjective a
  obtain ⟨b, rfl⟩ := (w228282.w694113 g r).surjective b
  rcases a with (a | a) | a | a <;> rcases b with (b | b) | b | b <;> simp [v602622, w228282.w683382, w228282.w694113, v394629]
theorem w975763 {p : v460876 G ℂ} {d : w300491 G} (e : p * w073643 T = w073643 T' * d) : d = p.toBlocks₂₁ * T + p.toBlocks₂₂ := by
  have := congrArg toRows₂ e
  rw [← fromBlocks_toBlocks p, w073643, w073643, fromBlocks_mul_fromRows, fromRows_mul] at this
  simpa using this.symm
theorem w603337 {γ : v460876 G ℤ} (h : (w810138.den γ T).det ≠ 0) : γ.map (Int.cast : ℤ → ℂ) * w073643 T = w073643 (w810138.v089970 γ T) * w810138.den γ T := by
  rw [w073643, w073643, fromRows_mul, w810138.v089970, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), w810138.den]
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), fromBlocks_mul_fromRows]
  simp
def v385319 (T : w300491 (g + r)) : ℝ := ((v918804 T).map im).det
theorem w813872 (h : T.IsSymm) : (w073643 T)ᴴ * J (Fin G) ℂ * w073643 T = (2 * I) • (T.map im).map ofReal := by
  rw [w073643, conjTranspose_fromRows_eq_fromCols_conjTranspose, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext a b
  simp [conjTranspose_apply, h.apply a b, Complex.ext_iff]
  ring
theorem w537878 {T T' d : w300491 (g + r)} {p : v460876 (g + r) ℂ} (h : T.IsSymm) (h' : T'.IsSymm) (c : pᴴ = pᵀ)
    (s : pᵀ * J _ ℂ * p = J _ ℂ) (l : ∀ j, p *ᵥ low ℂ g j = low ℂ g j) (e : p * w073643 T = w073643 T' * d) : v385319 T = ‖d.det‖ ^ 2 * v385319 T' := by
  have a : (T.map im).map ofReal = dᴴ * (T'.map im).map ofReal * d :=
    smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      show (2 * I) • _ = (2 * I) • _
      rw [← smul_mul_assoc, ← mul_smul_comm, ← w813872 h, ← w813872 h']
      calc _ = (p * w073643 T)ᴴ * J (Fin (g + r)) ℂ * (p * w073643 T) := by
            conv_lhs => rw [← s]
            simp only [conjTranspose_mul, c, Matrix.mul_assoc]
        _ = _ := by simp only [e, conjTranspose_mul, Matrix.mul_assoc])
  have u : ∀ (T : w300491 (g + r)) j, low ℂ g j ᵥ* J (Fin (g + r)) ℂ ᵥ* w073643 T = -Pi.single (Fin.natAdd g j) 1 := fun T j => by
    rw [vecMul_vecMul, J, w073643, fromBlocks_mul_fromRows]
    ext b; simp [low, one_apply, Pi.single_apply, eq_comm]
  have v : ∀ j b, d (Fin.natAdd g j) b = (Pi.single (Fin.natAdd g j) 1 : Fin (g + r) → ℂ) b := fun j b => by
    have := u T j
    rw [← s, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, l, vecMul_vecMul _ p, e, ← vecMul_vecMul, u,
      neg_vecMul, neg_inj] at this
    simpa using congrFun this b
  have w : d.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (v918804 d) (w228282.w476996 d) 0 1 := by
    ext (a | a) (b | b)
    exacts [rfl, rfl, (v a _).trans (by simp [Pi.single_apply, Fin.ext_iff]; omega),
      (v a _).trans (by simp [Pi.single_apply, one_apply, eq_comm])]
  have x : d.det = (v918804 d).det := by rw [← det_submatrix_equiv_self finSumFinEquiv, w, det_fromBlocks_zero₂₁, det_one, mul_one]
  have y := congrArg (fun A : w300491 (g + r) => (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det) a
  simp only [← submatrix_mul_equiv _ _ _ finSumFinEquiv, ← conjTranspose_submatrix, w] at y
  rw [← fromBlocks_toBlocks (((T'.map im).map ofReal).submatrix _ _), fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply] at y
  simp only [toBlocks_fromBlocks₁₁, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, det_mul, det_conjTranspose] at y
  have k : ∀ T : w300491 (g + r), (((T.map im).map ofReal).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det = (v385319 T : ℂ) :=
    fun T => (ofRealHom.map_det ((v918804 T).map im)).symm
  rw [k, k, ← x, mul_right_comm, star_def, conj_mul'] at y
  exact_mod_cast y
theorem w462018 {c : ℝ} (c0 : 0 < c) {τ : w300491 g} (h : w810138.v354052 c τ) : (c ^ 2) ^ g ≤ (τ.map im).det := by
  have H := h.1.2.isHermitian
  rw [H.det_eq_prod_eigenvalues, ← Fin.prod_const]
  gcongr with i
  have a := h.2.2.2.1 (H.eigenvectorBasis i)
  have b : ⇑(H.eigenvectorBasis i) ⬝ᵥ ⇑(H.eigenvectorBasis i) = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (H.eigenvectorBasis i)
    rw [H.eigenvectorBasis.orthonormal.1 i] at this
    simpa [dotProduct, pow_two] using this.symm
  rw [H.mulVec_eigenvectorBasis, dotProduct_smul, b, smul_eq_mul, mul_one] at a
  refine le_trans ?_ a
  rw [pow_two, ← mul_one (c * c), ← b, mul_assoc, dotProduct, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) c0.le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.2.1 j) (mul_self_nonneg _)
end

end

open w810138 (w467740 v886128)
open w228282 (w982834 w833695 v918804 low v602622 v394629 w819929 w907858 w781981 w008834)
variable {n g r : ℕ} {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {T : w300491 (g + r)} {μ : w295602 n ℂ}
  {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem w494679 (f : K →+* K') (x : w295602 n K) : v857391 ρ K' (f ∘ x) = f.mapMatrix (v857391 ρ K x) := by
  ext a b; simp [v857391, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w538760 (x : w295602 n ℚ) : v857391 ρ K (v508012 K x) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [v857391, v508012, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w691908.map (f : K →+* K') {p : v460876 (g + r) K} {a : w427199 n K} (h : w691908 ρ K p a) : w691908 ρ K' (p.map f) (a.map f) := by
  have l : ∀ {ι : Type} [DecidableEq ι] (i : ι), (Pi.single i 1 : ι → K') = f ∘ Pi.single i 1 := fun i => funext fun k => by
    simp [Pi.single_apply, apply_ite f]
  refine ⟨SymplecticGroup.mem_iff'.2 ?_, fun j => funext fun k => ?_, fun x => ?_⟩
  · rw [← Matrix.map_J _ f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 h.1]
  · rw [low, l, ← RingHom.map_mulVec]
    exact congrArg f (congrFun (h.2.1 j) k)
  · refine LinearMap.congr_fun ((Pi.basisFun K' (Fin n)).ext
      (f₁ := LinearMap.mulRight K' (p.map f) ∘ₗ v857391 ρ K' ∘ₗ (a.map f).mulVecLin) (f₂ := LinearMap.mulLeft K' (p.map f) ∘ₗ v857391 ρ K')
      fun i => ?_) x
    show v857391 ρ K' (a.map f *ᵥ _) * f.mapMatrix p = f.mapMatrix p * v857391 ρ K' _
    rw [Pi.basisFun_apply, l, show a.map f *ᵥ (f ∘ Pi.single i 1) = f ∘ (a *ᵥ Pi.single i 1) from
      funext fun k => (RingHom.map_mulVec _ _ _ _).symm, w494679, w494679, ← map_mul, ← map_mul, h.2.2]
theorem w588642.w113447 (w258653 : w781981) (h : w588642 ρ T μ) : w161820 (v857391 ρ ℂ) T μ := ⟨h.1.1, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
  have e : w228282.w779923 T * w073643 T = I • w073643 T := (((w258653 g r T h.1).2.1 _).2 rfl).1
  show (2 * I) • (v857391 ρ ℂ μ * w073643 T) = (2 * I) • (2 : ℂ)⁻¹ • w073643 T
  rw [← Matrix.smul_mul, ← h.2, e, smul_smul]
  congr 1; ring)⟩
theorem w588642.v089970 (w079641 : w810138.v972529) (w258653 : w781981) {β : w467740 (g + r)} {a : w427199 n ℤ} (A : w691908 ρ ℚ (v886128 β.1) (a.map Int.cast)) (h : w588642 ρ T μ) :
    w691908 ρ ℂ (β.1.map Int.cast) (a.map Int.cast) ∧ w588642 ρ (w810138.v089970 β.1 T) (a.map (Int.cast : ℤ → ℂ) *ᵥ μ) := by
  have c : ∀ {ι : Type} (b : Matrix ι ι ℤ), (b.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) = b.map Int.cast :=
    fun b => Matrix.ext fun _ _ => Rat.cast_intCast _
  have A' := A.map (Rat.castHom ℂ)
  obtain ⟨x, y, -⟩ := (w258653 g r T h.1).2.2.2 _ ⟨A.1, A.2.1⟩
  rw [← (w079641 _).1] at x y
  rw [show w228282.toC (v886128 β.1) = _ from c β.1] at y
  rw [v886128, c, c] at A'
  refine ⟨A', x, ?_⟩
  rw [y, h.2, mul_smul_comm, ← A'.2.2, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det A'.1)]
theorem w497977.w922289 (P : w497977 𝔲 D ρ) (w743280 : w008834) (t : T ∈ w982834 g r) : ∃ μ, w588642 ρ T μ := by
  obtain ⟨𝔭, a, b⟩ := (w743280 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (v857391 ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (P.w370625 A).1 ((a A).1 m)
    exact ⟨_, w538760 x⟩) (b T t).1.2.2
  exact ⟨(2 * I)⁻¹ • x, t, by rw [map_smul, smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero), e]⟩
def e2 (g : ℕ) (K : Type) [Field K] (m1 : w819929) : w228282.w599178 r K →ₗ[K] v460876 (g + r) K where
  toFun S := v602622 0 0 0 S
  map_add' S S' := by simpa using ((m1 g r).1 K 0 0 1 0 0 0 0 S S').1.symm
  map_smul' c S := by
    have := ((m1 g r).1 K 0 0 (c - 1) 0 0 0 0 S S).1
    simpa [sub_smul] using this.symm
omit [CharZero K] [CharZero K'] in
theorem w661821 (f : K →+* K') (S : w228282.w599178 r K) : f.mapMatrix (v602622 0 0 (0 : w228282.w772616 g r K) S) = v602622 0 0 0 (S.map f) := by
  ext a b
  obtain ⟨a, rfl⟩ := (w228282.w694113 g r).surjective a
  obtain ⟨b, rfl⟩ := (w228282.w694113 g r).surjective b
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [v602622, w228282.w683382]
omit [CharZero K] in
theorem w633628 {G : ℕ} : w238469 (0 : v460876 G K) := by simp [w238469]

variable (P : w497977 𝔲 D ρ) (w910061 : w748115) (m1 : w819929)
include P w910061
theorem w497977.w100606 {S : w228282.w599178 r K} (h : S.IsSymm) : ∃ s ∈ w779923 D.L D.w K 2, v857391 ρ K s = v602622 0 0 0 S := by
  obtain ⟨s, e⟩ := ((w910061 n g r 𝔲 D ρ P K).2.1 _).2 ⟨0, 0, 0, S, w633628, h, rfl⟩
  exact ⟨s, ((w910061 n g r 𝔲 D ρ P K).2.2.2.2.2 s).2 ⟨S, e⟩, e⟩
include m1
theorem w497977.w255345 (w894543 : w907858) (w258653 : w781981) {S : w300491 r} (h : S.IsSymm) {s : w295602 n ℂ} (e : v857391 ρ ℂ s = v602622 0 0 0 S) :
    w691908 ρ ℂ (1 + v602622 0 0 0 S) (1 + ad D.L ℂ s) ∧ ∀ T μ, w588642 ρ T μ → w588642 ρ (T + v394629 g S) ((1 + ad D.L ℂ s) *ᵥ μ) := by
  obtain ⟨-, b, c, -⟩ := w910061 n g r 𝔲 D ρ P ℂ
  have z : ∀ S' : w300491 r, v602622 0 0 (0 : w228282.w772616 g r ℂ) S' * v602622 0 0 0 S = 0 := fun S' => by
    rw [w727084, w727084, fromBlocks_multiply]; simp
  obtain ⟨p, q⟩ := ((m1 g r).2.1 ℂ _ 0).2 ⟨0, 0, S, w633628, h, rfl⟩
  have k : ∀ c' a v S', w238469 a → v602622 0 0 0 S * v602622 c' a v S' - v602622 c' a v S' * v602622 0 0 0 S = v602622 0 0 (0 : w228282.w772616 g r ℂ) ((2 * c') • S) :=
    fun c' a v S' i => by simpa [w228282.w601501] using ((m1 g r).1 ℂ 0 c' 0 0 a 0 v S S').2.2.2.2 w633628 i
  refine ⟨⟨SymplecticGroup.mem_iff'.2 ?_, fun j => by rw [add_mulVec, one_mulVec, q]; simp, fun x => ?_⟩, fun T μ t => ?_⟩
  · rw [transpose_add, transpose_one, add_mul, w460078 p]
    linear_combination (norm := noncomm_ring) -(J (Fin (g + r)) ℂ * z S)
  · obtain ⟨c', a, v, S', i, -, w⟩ := (b _).1 ⟨x, rfl⟩
    have u := z ((2 * c') • S)
    rw [← k c' a v S' i, ← w] at u
    rw [add_mulVec, one_mulVec, map_add, c, e]
    linear_combination (norm := noncomm_ring) u
  · obtain ⟨x, y, y', w, -⟩ := (w894543 g r).2.1 (v918804 T) t.1.2 (w228282.w340883 T) _ (((w894543 g r).1 T t.1).2.1.add h)
    rw [show w228282.v749107 _ _ _ = _ from (((w894543 g r).1 T t.1).2.2.2 S).symm] at x y y' w
    have u := (w258653 g r T t.1).2.2.1
    obtain ⟨c', a, v, S', i, -, o⟩ := (b _).1 ⟨(2 * I) • μ, rfl⟩
    rw [map_smul, ← t.2, u] at o
    obtain rfl := (((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1.1 o).2.1
    refine ⟨x, ?_⟩
    rw [add_mulVec, one_mulVec, map_add, c, e, smul_add, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← t.2, u, k _ _ _ _ i,
      (w258653 g r _ x).2.2.1, y, w, y', ← one_smul ℂ (v602622 0 0 0 _), ((m1 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    congr 1
    exacts [by simp, by simp, by simp, by module]
theorem w497977.v477196 {A : v460876 (g + r) K} {c : K} (h : w238469 A) (l : ∀ j, A *ᵥ low K g j = -c • low K g j) : ∃ x, v857391 ρ K x = A :=
  ((w910061 n g r 𝔲 D ρ P K).2.1 _).2 ⟨c, ((m1 g r).2.1 K A c).1 ⟨h, l⟩⟩
theorem w497977.w460362 : w765278 D.L (v857391 ρ ℂ) := by
  obtain ⟨a, b, c, -⟩ := w910061 n g r 𝔲 D ρ P ℂ
  refine ⟨a, fun x => ?_, c, fun S s => P.v477196 w910061 m1 (c := 0) ?_ fun j => ?_, P.v477196 w910061 m1 (c := -1) ?_ fun j => ?_⟩
  · obtain ⟨c, e⟩ := (b _).1 ⟨x, rfl⟩
    exact (((m1 g r).2.1 ℂ _ c).2 e).1
  · simp [w238469, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, s.eq]
  · ext (a | a) <;> simp [low]
  · simp [w238469, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
  · ext (a | a) <;> simp [low, one_apply, Pi.single_apply]
theorem w497977.v498322 (χ : w295602 n ℚ) : ∃ m : w228282.w599178 r ℚ, ∀ (S : w300491 r) s, S.IsSymm → v857391 ρ ℂ s = v602622 0 0 0 S →
    w228282.w221971 (m.map (Rat.cast : ℚ → ℂ) * S).trace * w228282.w221971 (v508012 ℂ χ ⬝ᵥ s) = 1 := by
  choose x _ e using fun i j : Fin r => P.w100606 w910061 (K := ℚ) (S := single i j 1 + single j i 1) (by
    rw [IsSymm, transpose_add, transpose_single, transpose_single, add_comm])
  refine ⟨of fun j i => -(χ ⬝ᵥ x i j) / 2, fun S s h q => ?_⟩
  obtain rfl : s = ∑ i, ∑ j, (S i j / 2) • (Rat.castHom ℂ ∘ x i j) := (w910061 n g r 𝔲 D ρ P ℂ).1 (by
    rw [q, ← congrArg (v602622 0 0 0) (w062694 h)]
    refine (map_sum (e2 g ℂ m1) _ _).trans ?_
    simp only [map_sum, map_smul, w494679, e, w661821]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    show v602622 _ _ _ _ = _
    congr 1
    ext; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)])
  have k : ∀ y : w295602 n ℚ, v508012 ℂ χ ⬝ᵥ (Rat.castHom ℂ ∘ y) = (χ ⬝ᵥ y : ℚ) := fun y => ((Rat.castHom ℂ).map_dotProduct _ _).symm
  rw [w228282.w221971, w228282.w221971, ← Complex.exp_add, ← mul_add, trace_mul_comm]
  simp only [trace, diag, mul_apply, dotProduct_sum, dotProduct_smul, k, ← Finset.sum_add_distrib, map_apply, of_apply]
  rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by push_cast; rw [smul_eq_mul]; ring, mul_zero, Complex.exp_zero]
omit P

theorem w676138 (w258653 : w781981) (pt : w188430) (w419095 : w448370) : w846000 := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ => by
  have R := P.w460362 w910061 m1
  obtain ⟨l, l', q, q'⟩ := R.w978243 (h₀.w113447 w258653) (N := w293545 D μ₀) rfl
  obtain ⟨e, dt⟩ := w419095 _ _ l l' q q'
  obtain ⟨B, t, a, b, c⟩ := R.w676138 q q'
  refine ⟨e, B, t, a, b, fun T μ h => ?_⟩
  obtain ⟨c1, c2, w915672⟩ := c T μ (h.w113447 w258653)
  refine ⟨⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, h⟩, c1⟩, fun F f => c2 F f.2.1 f.2.2, fun p a T' A h' => ?_⟩
  obtain ⟨d, d1, d2, d3⟩ := w915672 p a T' (SymplecticGroup.mem_iff'.1 A.1) A.2.2 (h'.w113447 w258653)
  refine ⟨d, _, d1, d2, ?_, dt d, d3⟩
  rintro rfl
  ext i j
  simp [(q _).1, one_apply, Pi.single_apply, eq_comm]

end w175273.v074069
