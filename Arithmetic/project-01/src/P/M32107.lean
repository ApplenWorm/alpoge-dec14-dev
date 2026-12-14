import Mathlib

set_option autoImplicit false

noncomputable section

open Set TensorProduct IntermediateField

namespace w675311.B.v999912
variable {K Ω R ι : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] {W : IntermediateField K R} {σ : Ω ≃ₐ[K] Ω} {α : R ≃+* R}
def w925012 (W : IntermediateField K R) (σ : Ω ≃ₐ[K] Ω) (α : R ≃+* R) : Prop := (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) ∧ ∀ w ∈ W, α w = w
omit [IsScalarTower K Ω R] in
theorem co (B : Module.Basis ι Ω R) (m : ∀ i, B i ∈ W) (h : w925012 W σ α) (x : R) (i : ι) : B.repr (α x) i = σ (B.repr x i) := by
  have : α x = Finsupp.linearCombination Ω B ((B.repr x).mapRange σ (map_zero σ)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (h := fun i (a : Ω) => a • B i) fun _ => zero_smul _ _]
    conv_lhs => rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finset.sum_congr rfl fun j _ => by beta_reduce; rw [Algebra.smul_def, map_mul, h.1, h.2 _ (m j), Algebra.smul_def]
  rw [this, B.repr_linearCombination, Finsupp.mapRange_apply]
theorem v430934 [CharZero K] [Algebra.IsAlgebraic K Ω] (g : ∀ a : W, IsAlgebraic K a → a ∈ (⊥ : IntermediateField K W)) {b : ι → W} (h : LinearIndependent K b) :
    LinearIndependent Ω fun i => (b i : R) := by
  refine linearIndependent_iff'.2 fun s c z i m => ?_
  obtain ⟨θ, t⟩ : ∃ θ : Ω, ∀ j ∈ s, c j ∈ K⟮θ⟯ := by
    have := (s.finite_toSet.image c).to_subtype
    have := finiteDimensional_adjoin (K := K) (S := c '' s) fun x _ => Algebra.IsIntegral.isIntegral x
    obtain ⟨θ, e⟩ := Field.exists_primitive_element K (adjoin K (c '' s))
    exact ⟨θ, fun j m => (lift_adjoin_simple K _ θ).le ⟨⟨c j, subset_adjoin K _ ⟨j, m, rfl⟩⟩, e.ge trivial, rfl⟩⟩
  have a : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have a' : IsIntegral K (algebraMap Ω R θ) := a.map (IsScalarTower.toAlgHom K Ω R)
  have d : (minpoly K θ).natDegree ≤ (minpoly W (algebraMap Ω R θ)).natDegree := by
    obtain ⟨q, e, u, v⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap K W) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => mem_bot.1 (g _
      (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic a') (minpoly.monic a'.tower_top) (minpoly.dvd_map_of_isScalarTower K W _) n).isAlgebraic)) (minpoly.monic a'.tower_top)
    refine (Polynomial.natDegree_le_natDegree (minpoly.min K θ v ((algebraMap Ω R).injective ?_))).trans_eq u
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap W, e, minpoly.aeval, map_zero]
  have l := (linearIndependent_pow (K := W) (algebraMap Ω R θ)).comp (Fin.castLE d) (Fin.castLE_injective d)
  choose! r e using fun j (m : j ∈ s) => (⟨_, (congrArg Subtype.val ((adjoin.powerBasis a).basis.sum_repr ⟨c j, t j m⟩)).symm.trans (by
    simp only [PowerBasis.coe_basis, adjoin.powerBasis_gen, IntermediateField.coe_sum, IntermediateField.coe_smul, IntermediateField.coe_pow]
    rfl)⟩ : ∃ r : Fin (minpoly K θ).natDegree → K, c j = ∑ n, r n • θ ^ n.1)
  have q := Fintype.linearIndependent_iff.1 l (fun n => ∑ j ∈ s, r j n • b j) (by
    rw [← z]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j m => ?_
    rw [e j m, Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_assoc, smul_assoc, Algebra.smul_def (θ ^ n.1), map_pow, mul_comm]
    rfl)
  rw [e i m]
  exact Finset.sum_eq_zero fun n _ => by rw [linearIndependent_iff'.1 h s (r · n) (q n) i m, zero_smul]
theorem ex [CharZero K] [Algebra.IsAlgebraic K Ω] (g : ∀ a : W, IsAlgebraic K a → a ∈ (⊥ : IntermediateField K W)) (t : adjoin Ω (W : Set R) = ⊤) :
    (∃ (ι : Type) (B : Module.Basis ι Ω R), ∀ i, B i ∈ W) ∧ ∀ σ : Ω ≃ₐ[K] Ω, ∃ α, w925012 W σ α := by
  let b := Module.Basis.ofVectorSpace K W
  have l := v430934 (Ω := Ω) g b.linearIndependent
  let μ : W ⊗[K] Ω →ₐ[W] R := Algebra.TensorProduct.lift (Algebra.ofId W R) (IsScalarTower.toAlgHom K Ω R) fun _ _ => .all _ _
  have e : ∀ (w : W) (c : Ω), μ (w ⊗ₜ c) = c • (w : R) := fun w c => (mul_comm _ _).trans (Algebra.smul_def c _).symm
  have e1 : ∀ c, μ (1 ⊗ₜ c) = algebraMap Ω R c := fun c => one_mul _
  have e2 : ∀ w : W, μ (w ⊗ₜ 1) = w := fun w => (e w 1).trans (one_smul _ _)
  have s : Function.Surjective μ := fun x => adjoin_induction Ω (p := fun x _ => x ∈ μ.range) (fun x m => ⟨_, e2 ⟨x, m⟩⟩) (fun c => ⟨_, e1 c⟩) (fun _ _ _ _ => add_mem)
    (fun x _ m => μ.range.inv_mem_of_algebraic (x := ⟨x, m⟩) (m.elim fun y q => q ▸ ((Algebra.IsIntegral.isIntegral y).map μ).isAlgebraic)) (fun _ _ _ _ => mul_mem) (t.ge trivial)
  have i : Function.Injective μ := (injective_iff_map_eq_zero μ).2 fun x z => by
    obtain ⟨c, rfl⟩ := eq_repr_basis_left b x
    rw [map_finsuppSum] at z
    rw [linearIndependent_iff.1 l c ((Finset.sum_congr rfl fun j _ => (e _ _).symm).trans z), Finsupp.sum_zero_index]
  let ν := RingEquiv.ofBijective μ ⟨i, s⟩
  refine ⟨⟨_, .mk l fun x _ => ?_, fun j => by rw [Module.Basis.mk_apply]; exact (b j).2⟩, fun σ =>
    ⟨ν.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := K) (A₁ := W)) σ).toRingEquiv.trans ν), fun c => ?_, fun w m => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := s x
    obtain ⟨c, rfl⟩ := eq_repr_basis_left b x
    rw [map_finsuppSum]
    exact Submodule.sum_mem _ fun j _ => (congrArg (· ∈ _) (e (b j) (c j))).mpr (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · rw [RingEquiv.trans_apply, (ν.symm_apply_eq (y := 1 ⊗ₜ c)).2 (e1 c).symm]
    exact e1 _
  · rw [RingEquiv.trans_apply, (ν.symm_apply_eq (x := w) (y := ⟨w, m⟩ ⊗ₜ 1)).2 (e2 ⟨w, m⟩).symm]
    exact (e ⟨w, m⟩ (σ 1)).trans (by rw [map_one, one_smul])
omit [IsScalarTower K Ω R] in
theorem w309973 {W' : IntermediateField K R} {β : R ≃+* R} (h : w925012 W σ α) (h' : w925012 W' σ β) : ∃ a : R ≃ₐ[Ω] R, β = α.trans a :=
  ⟨⟨α.symm.trans β, map_mul (α.symm.trans β), map_add (α.symm.trans β), fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact (congrArg β (α.symm_apply_eq.2 (h.1 c).symm)).trans (h'.1 c)⟩, RingEquiv.ext fun x => congrArg β (α.symm_apply_apply x).symm⟩
theorem w361913 [IsGalois K Ω] [Finite (R ≃ₐ[Ω] R)] {𝓕 : Set (IntermediateField K R)} (h : ∀ W ∈ 𝓕, (∃ (ι : Type) (B : Module.Basis ι Ω R), ∀ i, B i ∈ W) ∧ ∀ σ : Ω ≃ₐ[K] Ω, ∃ α, w925012 W σ α)
    {I : (Ω ≃ₐ[K] Ω) → Prop} (u : ∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ σ α β, I σ → w925012 W σ α → w925012 W' σ β → α = β) (M : IntermediateField K Ω) [FiniteDimensional K M]
    (hM : ∀ y : Ω, (minpoly K y).natDegree ≤ Nat.card (R ≃ₐ[Ω] R) → (∀ σ, I σ → σ y = y) → y ∈ M) : 𝓕.Finite := by
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨W₀, m₀⟩
  · exact finite_empty
  choose! α l using fun W m => (h W m).2
  obtain ⟨ι, B, b⟩ := (h W₀ m₀).1
  have fx : ∀ σ : Ω ≃ₐ[K] Ω, (∀ y ∈ M, σ y = y) → ∀ W ∈ 𝓕, ∀ w ∈ W, α W₀ σ w = w := fun σ s W m w q => B.ext_elem fun i => (co B b (l W₀ m₀ σ) w i).trans (s _ (hM _ (by
    rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K _) (Normal.splits inferInstance (B.repr w i)), ← Nat.card_eq_fintype_card]
    refine (Nat.card_mono (finite_range fun a : R ≃ₐ[Ω] R => B.repr (a w) i) fun y m' => ?_).trans (Finite.card_range_le _)
    obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (B.repr w i)) (Polynomial.aeval_eq_zero_of_mem_rootSet m')
    obtain ⟨a, e⟩ := w309973 (l W m τ) (l W₀ m₀ τ)
    exact ⟨a, by rw [← co B b (l W₀ m₀ τ), e, RingEquiv.trans_apply, (l W m τ).2 w q]; rfl⟩) fun τ t => by
      rw [← co B b (l W₀ m₀ τ), u W₀ m₀ W m τ _ _ t (l W₀ m₀ τ) (l W m τ), (l W m τ).2 w q]))
  obtain ⟨r, hr⟩ : ∃ r : (M →ₐ[K] Ω) → Ω ≃ₐ[K] Ω, ∀ σ : Ω ≃ₐ[K] Ω, ∃ φ, ∀ y ∈ M, r φ y = σ y :=
    ⟨Function.invFun fun σ : Ω ≃ₐ[K] Ω => σ.toAlgHom.comp M.val, fun σ => ⟨_, fun y m =>
      DFunLike.congr_fun (Function.invFun_eq (f := fun σ : Ω ≃ₐ[K] Ω => σ.toAlgHom.comp M.val) ⟨σ, rfl⟩) ⟨y, m⟩⟩⟩
  have le : ∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, (∀ φ, α W (r φ) = α W' (r φ)) → W ≤ W' := fun W m W' m' e w q => by
    obtain ⟨κ, B', b'⟩ := (h W' m').1
    rw [← B'.linearCombination_repr w]
    refine sum_mem fun i _ => ?_
    obtain ⟨c, z⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (B'.repr w i)).2 fun σ => by
      obtain ⟨φ, p⟩ := hr σ
      have f := fx (σ.trans (r φ).symm) fun y m => (r φ).symm_apply_eq.2 (p y m).symm
      rw [← co (α := (α W₀ (σ.trans (r φ).symm)).trans (α W' (r φ))) B' b' ⟨fun c => by
        rw [RingEquiv.trans_apply, (l W₀ m₀ _).1, (l W' m' _).1, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply],
        fun x v => by rw [RingEquiv.trans_apply, f W' m' x v, (l W' m' _).2 x v]⟩, RingEquiv.trans_apply, f W m w q, ← e, (l W m _).2 w q]
    change B'.repr w i • B' i ∈ W'
    rw [← z, algebraMap_smul]
    exact W'.smul_mem (b' i)
  refine Finite.of_finite_image (f := fun W φ => α W (r φ)) ((Finite.pi' fun φ => finite_range fun a : R ≃ₐ[Ω] R => (α W₀ (r φ)).trans (a : R ≃+* R)).subset ?_)
    fun W m W' m' e => (le W m W' m' (congrFun e)).antisymm (le W' m' W m (congrFun e.symm))
  rintro _ ⟨W, m, rfl⟩ φ
  exact (w309973 (l W₀ m₀ _) (l W m _)).imp fun _ => Eq.symm
end w675311.B.v999912
