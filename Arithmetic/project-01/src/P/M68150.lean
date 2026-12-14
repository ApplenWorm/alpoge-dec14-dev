import Mathlib
set_option autoImplicit false

noncomputable section
open Set IntermediateField
namespace w675311.C.w003379
variable {K Ω R ι : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [IsGalois K Ω]

theorem v857391 [Finite ι] {L : IntermediateField K Ω} {r : ι → Ω ≃ₐ[K] Ω} (h : ∀ σ : Ω ≃ₐ[K] Ω, ∃ a, ∀ y ∈ L, r a y = σ y) : Module.rank K L ≤ Nat.card ι := by
  refine rank_le fun s l => ?_
  have := (s.finite_toSet.image L.val).to_subtype
  have := finiteDimensional_adjoin (K := K) (S := L.val '' s) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨θ, e⟩ := Field.exists_primitive_element K (adjoin K (L.val '' s))
  have l' : LinearIndependent K fun i : s => (⟨_, subset_adjoin K _ ⟨i.1, i.2, rfl⟩⟩ : adjoin K (L.val '' s)) :=
    .of_comp (adjoin K (L.val '' s)).val.toLinearMap (l.map' L.val.toLinearMap (LinearMap.ker_eq_bot.2 L.val.injective))
  refine (Fintype.card_coe s).ge.trans (l'.fintype_card_le_finrank.trans ?_)
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq K θ).1 e, IntermediateField.minpoly_eq,
    ← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K _) (Normal.splits inferInstance θ.1), ← Nat.card_eq_fintype_card]
  refine (Nat.card_mono (finite_range fun a => r a θ) fun y m => ?_).trans (Finite.card_range_le _)
  obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ.1) (Polynomial.aeval_eq_zero_of_mem_rootSet m)
  exact (h τ).imp fun a q => q _ ((adjoin_le_iff (T := L)).2 (image_subset_iff.2 fun x _ => x.2) θ.2)
omit [IsGalois K Ω] in
theorem v772921 {S : Set Ω} {σ τ : Ω ≃ₐ[K] Ω} (h : ∀ y ∈ S, σ y = τ y) : ∀ y ∈ adjoin K S, σ y = τ y := fun y m =>
  DFunLike.congr_fun (adjoin_algHom_ext K (φ₁ := σ.toAlgHom.comp (val _)) (φ₂ := τ.toAlgHom.comp (val _)) h) ⟨y, m⟩
variable [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R]
theorem w361913 [Finite (R ≃ₐ[Ω] R)] {𝓕 : Set (IntermediateField K R)} {V : (Ω ≃ₐ[K] Ω) → R ≃+* R → Prop} (tr : ∀ σ τ α β, V σ α → V τ β → V (σ.trans τ) (α.trans β))
    (hB : ∀ W ∈ 𝓕, ∃ (κ : Type) (B : Module.Basis κ Ω R), (∀ i, B i ∈ W) ∧ ∀ σ α, (V σ α ∧ ∀ w ∈ W, α w = w) → ∀ x i, B.repr (α x) i = σ (B.repr x i))
    (hα : ∀ W ∈ 𝓕, ∀ σ, ∃ α, V σ α ∧ ∀ w ∈ W, α w = w)
    (w309973 : ∀ (W W' : IntermediateField K R) σ α β, (V σ α ∧ ∀ w ∈ W, α w = w) → (V σ β ∧ ∀ w ∈ W', β w = w) → ∃ a : R ≃ₐ[Ω] R, β = α.trans a)
    {I : (Ω ≃ₐ[K] Ω) → Prop} (u : ∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ σ α β, I σ → (V σ α ∧ ∀ w ∈ W, α w = w) → (V σ β ∧ ∀ w ∈ W', β w = w) → α = β) {𝓛 : Finset (IntermediateField K Ω)} {c : ℕ}
    (hc : Nat.card (R ≃ₐ[Ω] R) ≤ c) (hL : ∀ L : IntermediateField K Ω, Module.rank K L ≤ c → (∀ y ∈ L, ∀ σ, I σ → σ y = y) → L ∈ 𝓛) : 𝓕.encard ≤ (𝓛.card * c ^ c : ℕ) := by
  classical
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨W₀, m₀⟩
  · simp
  have := Fintype.ofFinite (R ≃ₐ[Ω] R)
  choose! α l using hα
  choose! a ha using fun W (m : W ∈ 𝓕) σ => w309973 W W₀ σ _ _ (l W m σ) (l W₀ m₀ σ)
  obtain ⟨κ, B, -, b⟩ := hB W₀ m₀
  obtain ⟨L, eL⟩ : ∃ L : IntermediateField K R → IntermediateField K Ω, ∀ W, L W = adjoin K {y | ∃ w ∈ W, ∃ i, B.repr w i = y} := ⟨_, fun _ => rfl⟩
  have e : ∀ W ∈ 𝓕, ∀ σ, ∀ w ∈ W, ∀ i, σ (B.repr w i) = B.repr (a W σ w) i := fun W m σ w q i => by
    rw [← b σ _ (l W₀ m₀ σ), ha W m σ, RingEquiv.trans_apply, (l W m σ).2 w q]
    rfl
  have w321856 : ∀ M : IntermediateField K Ω, (∃ W ∈ 𝓕, L W = M) → ∃ r : (R ≃ₐ[Ω] R) → Ω ≃ₐ[K] Ω, ∀ σ : Ω ≃ₐ[K] Ω, ∃ j, ∀ y ∈ M, r j y = σ y := by
    rintro _ ⟨W, m, rfl⟩
    refine ⟨Function.invFun (a W), fun σ => ⟨a W σ, eL W ▸ v772921 ?_⟩⟩
    rintro _ ⟨w, q, i, rfl⟩
    rw [e W m _ w q, e W m _ w q, Function.invFun_eq (f := a W) ⟨σ, rfl⟩]
  choose! r hr using w321856
  have fx : ∀ W, ∀ σ : Ω ≃ₐ[K] Ω, (∀ y ∈ L W, σ y = y) → ∀ w ∈ W, α W₀ σ w = w := fun W σ s w q =>
    B.ext_elem fun i => (b σ _ (l W₀ m₀ σ) w i).trans (s _ (eL W ▸ subset_adjoin K _ ⟨w, q, i, rfl⟩))
  have le : ∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, L W = L W' → (∀ j, a W (r (L W) j) = a W' (r (L W) j)) → W ≤ W' := fun W m W' m' s t w q => by
    obtain ⟨κ', B', p, b'⟩ := hB W' m'
    rw [← B'.linearCombination_repr w]
    refine sum_mem fun i _ => ?_
    obtain ⟨d, z⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (B'.repr w i)).2 fun σ => by
      obtain ⟨j, v⟩ := hr _ ⟨W, m, rfl⟩ σ
      have f : ∀ y ∈ L W, (σ.trans (r (L W) j).symm) y = y := fun y n => (r (L W) j).symm_apply_eq.2 (v y n).symm
      have g : α W' (r (L W) j) w = w := (a W' (r (L W) j)).injective ((DFunLike.congr_fun (ha W' m' _) w).symm.trans ((DFunLike.congr_fun (ha W m _) w).trans (by
        rw [RingEquiv.trans_apply, (l W m _).2 w q, t]
        rfl)))
      have := b' _ _ ⟨tr _ _ _ _ (l W₀ m₀ _).1 (l W' m' (r (L W) j)).1, fun x n => by rw [RingEquiv.trans_apply, fx W' _ (fun y n => f y (s.ge n)) x n, (l W' m' _).2 x n]⟩ w i
      rw [RingEquiv.trans_apply, fx W _ f w q, g] at this
      simpa using this.symm
    change B'.repr w i • B' i ∈ W'
    rw [← z, algebraMap_smul]
    exact W'.smul_mem (p i)
  refine (encard_le_encard_of_injOn (t := ↑(𝓛 ×ˢ (Finset.univ : Finset ((R ≃ₐ[Ω] R) → R ≃ₐ[Ω] R)))) (f := fun W => (L W, fun j => a W (r (L W) j))) (fun W m => ?_) fun W m W' m' q => ?_).trans ?_
  · refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨hL _ ((v857391 (hr _ ⟨W, m, rfl⟩)).trans (Nat.cast_le.2 hc)) fun y n σ i => v772921 (τ := AlgEquiv.refl) ?_ y ((eL W).le n), Finset.mem_univ _⟩)
    rintro _ ⟨w, q, j, rfl⟩
    rw [← b σ _ (l W₀ m₀ σ), u W₀ m₀ W m σ _ _ i (l W₀ m₀ σ) (l W m σ), (l W m σ).2 w q]
    rfl
  · obtain ⟨s, t⟩ := Prod.mk.inj q
    exact le_antisymm (le W m W' m' s fun j => (congrFun t j).trans (by rw [s])) (le W' m' W m s.symm fun j => (congrFun t j).symm.trans (by rw [s]))
  · rw [encard_coe_eq_coe_finsetCard, Finset.card_product, Finset.card_univ, Fintype.card_fun, ← Nat.card_eq_fintype_card]
    exact Nat.cast_le.2 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right (Nat.card_pos.trans_le hc) hc)))
theorem fin {A : Type} {c : ℕ} (h : ENat.card A ≤ c) : Finite A ∧ Nat.card A ≤ c := by
  have : Finite A := ENat.card_lt_top.1 (h.trans_lt (ENat.natCast_lt_top c))
  exact ⟨this, by rwa [ENat.card_eq_coe_natCard, Nat.cast_le] at h⟩
end w675311.C.w003379
