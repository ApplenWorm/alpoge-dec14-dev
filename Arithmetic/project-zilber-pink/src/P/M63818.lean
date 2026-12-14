import P.M05104
import P.M35656

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex FreeAlgebra
open scoped ComplexOrder Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {κ m : Type} [Fintype κ] [Fintype m] [DecidableEq m] {c : κ → κ → κ → ℝ}

theorem v407508 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (b : Module.Basis κ ℂ 𝔤) (w093081 : ∀ i j k, c i j k = c k i j)
    (al : ∀ i j k, c i j k = -c j i k) (pf : ∀ a : κ → ℂ, (∀ i j, ∑ k, c i j k • a k = 0) → a = 0)
    (hb : ∀ i j, ⁅b i, b j⁆ = ∑ k, (c i j k : ℂ) • b k) : LieAlgebra.IsKilling ℂ 𝔤 := by
  classical
  refine ⟨eq_bot_iff.2 fun x hx => ?_⟩
  have A : ∀ (a : κ → ℂ) k j, LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (∑ i, a i • b i)) k j = ∑ i, c j k i • a i :=
    fun a k j => by
      rw [LinearMap.toMatrix_apply, LieAlgebra.ad_apply, sum_lie, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_lie, hb, map_smul, Finsupp.smul_apply, b.repr_sum_self, w093081 j, real_smul, mul_comm]; rfl
  have := (LieIdeal.mem_killingCompl ℂ 𝔤 ⊤).1 hx (∑ i, (-star (b.repr x i)) • b i) trivial
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_comp b b b] at this
  have e : LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (∑ i, (-star (b.repr x i)) • b i)) =
      (LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 x))ᴴ := by
    ext k j
    conv_rhs => rw [conjTranspose_apply, ← b.sum_repr x, A, star_sum]
    rw [A]
    exact Finset.sum_congr rfl fun i _ => by rw [al j]; simp
  rw [e, trace_conjTranspose_mul_self_eq_zero_iff] at this
  have z := pf (b.repr x) fun i j => by rw [← A, b.sum_repr, this]; rfl
  rw [LieSubmodule.mem_bot, ← b.sum_repr x, z]; simp

omit [Fintype κ] in
theorem w659818 (p : FreeAlgebra ℂ κ) : Continuous fun X : κ → Matrix m m ℂ => lift ℂ X p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]; exact continuous_const
  | grade1 x => simp only [lift_ι_apply]; exact continuous_apply x
  | mul a b p q => simp only [map_mul]; exact p.mul q
  | add a b p q => simp only [map_add]; exact p.add q
omit [Fintype κ] in
theorem w686691 (X : κ → Matrix m m ℂ) {g g' : Matrix m m ℂ} (h : g * g' = 1) (p : FreeAlgebra ℂ κ) :
    lift ℂ (fun j => g * X j * g') p = g * lift ℂ X p * g' := by
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, mul_assoc, h, mul_one]
  | grade1 x => simp only [lift_ι_apply]
  | mul a b p q => rw [map_mul, map_mul, p, q, mul_assoc _ g', ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 h, one_mul,
      ← mul_assoc, ← mul_assoc]
  | add a b p q => rw [map_add, map_add, p, q, mul_add, add_mul]

variable (w093081 : ∀ i j k, c i j k = c k i j) (al : ∀ i j k, c i j k = -c j i k)
  (pf : ∀ a : κ → ℂ, (∀ i j, ∑ k, c i j k • a k = 0) → a = 0) {X₀ : κ → Matrix m m ℂ}
  (w059037 : ∀ i j, X₀ i * X₀ j - X₀ j * X₀ i = ∑ k, c i j k • X₀ k)
include w093081 pf w059037
theorem w478088 : ∃ X : κ → Matrix m m ℂ, (∀ k, (X k)ᴴ = -X k) ∧
    ∀ p, (lift ℂ X₀ p = 0 → lift ℂ X p = 0) ∧ (lift ℂ X p).det = (lift ℂ X₀ p).det := by
  obtain ⟨X, h, cr⟩ := w057009 (S := {X | ∀ p, (lift ℂ X₀ p = 0 → lift ℂ X p = 0) ∧ (lift ℂ X p).det = (lift ℂ X₀ p).det})
    (by
      simp only [Set.setOf_forall, Set.setOf_and]
      exact isClosed_iInter fun p => (isClosed_iInter fun _ => isClosed_eq (w659818 p) continuous_const).inter
        (isClosed_eq (w659818 p).matrix_det continuous_const)) (X₀ := X₀) (fun p => ⟨id, rfl⟩) fun X h g g' e p => by
      rw [w686691 X e]
      exact ⟨fun z => by rw [(h p).1 z, mul_zero, zero_mul],
        by rw [det_mul_comm, ← mul_assoc, mul_eq_one_comm.1 e, one_mul, (h p).2]⟩
  refine ⟨X, fun k => eq_neg_of_add_eq_zero_right (Matrix.ext fun a b => congrFun (pf (fun k => (X k + (X k)ᴴ) a b)
    fun i j => ?_) k), h⟩
  have := w812100 w093081 (fun i j => by
    have := (h (ι ℂ i * ι ℂ j - ι ℂ j * ι ℂ i - ∑ k, (c i j k : ℂ) • ι ℂ k)).1
    simp only [map_sub, map_mul, map_sum, map_smul, lift_ι_apply, sub_eq_zero] at this
    simp only [coe_smul] at this
    exact this (w059037 i j)) cr i j
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply] using congrFun (congrFun this a) b
include al
theorem v774571 (w : w260135.w006683) (li : LinearIndependent ℂ X₀) (W : Submodule ℂ (m → ℂ)) (h : ∀ k, ∀ v ∈ W, X₀ k *ᵥ v ∈ W) :
    ∃ C, IsCompl W C ∧ ∀ p, ∀ v ∈ C, lift ℂ X₀ p *ᵥ v ∈ C := by
  let f := (Matrix.toLinAlgEquiv' : Matrix m m ℂ ≃ₐ[ℂ] _)
  have hb : ∀ i j, ⁅f (X₀ i), f (X₀ j)⁆ = ∑ k, (c i j k : ℂ) • f (X₀ k) := fun i j => by
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, w059037, map_sum]
    simp only [← map_smul, coe_smul]
  let 𝔤 : LieSubalgebra ℂ (Module.End ℂ (m → ℂ)) :=
    { Submodule.span ℂ (Set.range (f ∘ X₀)) with
      lie_mem' := fun {x y} a b => by
        obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 a
        obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 b
        change _ ∈ Submodule.span ℂ (Set.range (f ∘ X₀))
        simp only [sum_lie, lie_sum, smul_lie, lie_smul, Function.comp_apply, hb]
        exact sum_mem fun _ _ => Submodule.smul_mem _ _ (sum_mem fun _ _ => Submodule.smul_mem _ _
          (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))) }
  let b : Module.Basis κ ℂ 𝔤 := Module.Basis.span (li.map' f.toLinearEquiv.toLinearMap f.toLinearEquiv.ker)
  have w747348 : ∀ i, 𝔤.incl (b i) = f (X₀ i) := fun i => congrArg Subtype.val (Module.Basis.span_apply _ i)
  have : FiniteDimensional ℂ 𝔤 := b.finiteDimensional_of_finite
  have := w ℂ 𝔤 (v407508 b w093081 al pf fun i j => (show Function.Injective 𝔤.incl from Subtype.val_injective) (by
    simp only [LieHom.map_lie, map_sum, map_smul, w747348, hb])) (m → ℂ)
  obtain ⟨C, hC⟩ := exists_isCompl ({ W with
    lie_mem := fun {x v} a => by
      obtain ⟨s, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 x.2
      change x.1 v ∈ W
      rw [← e, LinearMap.sum_apply]
      exact sum_mem fun k _ => W.smul_mem _ (h k v a) } : LieSubmodule ℂ 𝔤 (m → ℂ))
  refine ⟨C.toSubmodule, LieSubmodule.isCompl_toSubmodule.2 hC, fun p => ?_⟩
  induction p using FreeAlgebra.induction with
  | grade0 r => exact fun v a => by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
                                    exact Submodule.smul_mem _ _ a
  | grade1 x => exact fun v a => by rw [lift_ι_apply]; exact C.lie_mem (x := ⟨_, Submodule.subset_span ⟨x, rfl⟩⟩) a
  | mul a b p q => exact fun v a => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q v a)
  | add a b p q => exact fun v a => by rw [map_add, add_mulVec]; exact add_mem (p v a) (q v a)

theorem w317477 (w : w260135.w006683) (li : LinearIndependent ℂ X₀) {v₀ : m → ℂ} (w592866 : ∀ v, ∃ p, lift ℂ X₀ p *ᵥ v₀ = v)
    (sp : ∀ p, lift ℂ X₀ p *ᵥ v₀ = 0 → lift ℂ X₀ p = 0) :
    ∃ H : Matrix m m ℂ, H.PosDef ∧ ∀ k, (X₀ k)ᴴ * H = -(H * X₀ k) := by
  obtain ⟨X, sk, h⟩ := w478088 w093081 pf w059037
  let ev := (mulVecBilin ℂ ℂ).flip v₀ ∘ₗ (lift ℂ X₀).toLinearMap
  obtain ⟨C, c1, c2⟩ := v774571 w093081 al pf w059037 w li ((LinearMap.ker (lift ℂ X).toLinearMap).map ev) (by
    rintro k _ ⟨p, a, rfl⟩
    refine ⟨ι ℂ k * p, show lift ℂ X _ = 0 by rw [map_mul, show lift ℂ X p = 0 from a, mul_zero], ?_⟩
    change lift ℂ X₀ _ *ᵥ v₀ = X₀ k *ᵥ lift ℂ X₀ p *ᵥ v₀
    rw [map_mul, lift_ι_apply, mulVec_mulVec])
  obtain ⟨_, ⟨j, w271445, rfl⟩, v, v1, e⟩ := Submodule.mem_sup.1 (c1.sup_eq_top.ge (Submodule.mem_top (x := v₀)))
  have e' : lift ℂ X₀ (1 - j) *ᵥ v₀ = v := by
    rw [map_sub, map_one, sub_mulVec, one_mulVec]; exact (eq_sub_of_add_eq' e).symm
  have u : IsUnit (lift ℂ X₀ (1 - j)).det := by
    rw [← (h _).2, map_sub, map_one, show lift ℂ X j = 0 from w271445, sub_zero, det_one]; exact isUnit_one
  have fa : ∀ p, lift ℂ X p = 0 → lift ℂ X₀ p = 0 := fun p z => by
    have := sp (p * (1 - j)) (Submodule.disjoint_def.1 c1.disjoint _ ⟨_, show lift ℂ X _ = 0 by
      rw [map_mul, z, zero_mul], rfl⟩ (by rw [map_mul, ← mulVec_mulVec, e']; exact c2 p v v1))
    rw [← mul_nonsing_inv_cancel_right _ (lift ℂ X₀ p) u, ← map_mul, this, zero_mul]
  choose q hq using fun k => w592866 (Pi.single k 1)
  let Φ : Matrix (m × m) m ℂ := Matrix.of fun a k => lift ℂ X (q k) a.1 a.2
  have φ : ∀ p, Φ *ᵥ lift ℂ X₀ p *ᵥ v₀ = fun a => lift ℂ X p a.1 a.2 := fun p => by
    have := (h (∑ k, (lift ℂ X₀ p *ᵥ v₀) k • q k - p)).1 (sp _ (by
      simp only [map_sub, map_sum, map_smul, sub_mulVec, sum_mulVec, smul_mulVec, hq, sub_eq_zero]
      exact (pi_eq_sum_univ' _).symm))
    rw [map_sub, sub_eq_zero] at this
    ext a
    rw [← this]
    simp [Φ, mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have w864767 : ∀ k, Φ * X₀ k = (X k ⊗ₖ (1 : Matrix m m ℂ)) * Φ := fun k => by
    ext a l
    have := congrFun (φ (ι ℂ k * q l)) a
    rw [map_mul, map_mul, lift_ι_apply, lift_ι_apply, ← mulVec_mulVec, hq, mulVec_mulVec, mulVec_single_one] at this
    refine this.trans ?_
    simp [Φ, mul_apply, Fintype.sum_prod_type, one_apply]
  refine ⟨Φᴴ * Φ, PosDef.conjTranspose_mul_self _ ((injective_iff_map_eq_zero Φ.mulVecLin).2 fun v z => ?_), fun k => ?_⟩
  · obtain ⟨p, rfl⟩ := w592866 v
    rw [fa p (Matrix.ext fun a b => congrFun ((φ p).symm.trans z) (a, b)), zero_mulVec]
  · have : (X k ⊗ₖ (1 : Matrix m m ℂ))ᴴ = -(X k ⊗ₖ (1 : Matrix m m ℂ)) := by
      rw [conjTranspose_kronecker, sk, conjTranspose_one]; ext; simp
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc, w864767, conjTranspose_mul, this, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]

end w581521.w418758
