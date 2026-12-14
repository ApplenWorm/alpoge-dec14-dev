import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w767420

open Module IntermediateField

theorem v259755 {k k' M M' : Type} [Field k] [Field k'] [Algebra k k'] [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] [Module k' M'] [IsScalarTower k k' M']
    {ε : M →ₗ[k] M'} (h : IsBaseChange k' ε) (N : Submodule k M) (N' : Submodule k' M')
    [FiniteDimensional k N] [FiniteDimensional k' N'] (hN : ∀ x ∈ N, ε x ∈ N') :
    finrank k N ≤ finrank k' N' := by
  classical
  let b := Module.finBasis k N
  let v : Fin (finrank k N) → M := fun i => (b i : M)
  have w573381 : LinearIndependent k v := b.linearIndependent.map' N.subtype N.ker_subtype
  have hs : LinearIndepOn k id (Set.range v) := (linearIndepOn_id_range_iff w573381.injective).2 w573381
  let B := Basis.extend hs
  let B' := IsBaseChange.basis B h
  let j : Fin (finrank k N) → hs.extend (Set.subset_univ _) :=
    fun i => ⟨v i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun a c hac =>
    w573381.injective (by have h' := congrArg Subtype.val hac; exact h')
  have hli : LinearIndependent k' (fun i => ε (v i)) := by
    have := B'.linearIndependent.comp j hj
    convert this using 1
    funext i
    simp [B', B, j, IsBaseChange.basis_apply, Basis.coe_extend]
  let w : Fin (finrank k N) → N' := fun i => ⟨ε (v i), hN _ (b i).2⟩
  have hw : LinearIndependent k' w := LinearIndependent.of_comp N'.subtype hli
  simpa using hw.fintype_card_le_finrank

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

theorem v509008 (x y : K) (hy : y ∈ Algebra.adjoin k {x}) :
    algebraMap K K' y ∈ Algebra.adjoin k' {algebraMap K K' x} := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.1 hz]
    exact Algebra.subset_adjoin rfl
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

def hom (x : K) : Algebra.adjoin k {x} →+* Algebra.adjoin k' {algebraMap K K' x} where
  toFun y := ⟨algebraMap K K' y, v509008 x y.1 y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem v950772 (x f : K) (x' : K') (hx : algebraMap K K' x = x')
    (hf : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k' {x'}) (algebraMap K K' f) := by
  subst hx
  refine IsIntegral.map_of_comp_eq (hom (k := k) (k' := k') x) (algebraMap K K') ?_ hf
  ext y
  rfl

theorem v798554 (φ : K) (m : ℕ) (f : K) (hf : f ∈ w705092.w146028 k φ m) :
    algebraMap K K' f ∈ w705092.w146028 k' (algebraMap K K' φ) m := by
  have : w705092.w146028 k φ m ≤
      ((w705092.w146028 k' (algebraMap K K' φ) m).restrictScalars k).comap
        (IsScalarTower.toAlgHom k K K').toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨h1, h2⟩
    refine Submodule.subset_span ⟨v950772 φ y _ rfl h1, ?_⟩
    have := v950772 (k := k) (k' := k') φ⁻¹ (y / φ ^ m) _ (map_inv₀ (algebraMap K K') φ) h2
    rwa [map_div₀, map_pow] at this
  exact this hf

theorem v489398 (ω : Ω[K⁄k]) (hω : ω ∈ w097822 k K) :
    KaehlerDifferential.map k k' K K' ω ∈ w097822 k' K' := by
  simp only [w097822, Submodule.mem_iInf] at hω ⊢
  intro W hW
  let O := W.comap (algebraMap K K')
  have hO : ∀ c : k, algebraMap k K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k k' K']
    exact hW _
  have hle : w285463.w334086 k (O : Set K) ≤
      ((w285463.w334086 k' (W : Set K')).restrictScalars k).comap
        ((KaehlerDifferential.map k k' K K').restrictScalars k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, u, hu, rfl⟩
    show KaehlerDifferential.map k k' K K' (c • KaehlerDifferential.D k K u) ∈
      w285463.w334086 k' (W : Set K')
    rw [LinearMap.map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul K' c (KaehlerDifferential.D k' K' (algebraMap K K' u))]
    exact Submodule.subset_span ⟨_, hc, _, hu, rfl⟩
  exact hle (hω O hO)

end

end w767420

theorem w465323 : w704254 := by
  intro _ _ hFG _ hEF k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj g hg
  obtain ⟨w489992, w528654, w795580⟩ := hEF k K k' K' hK halg hadj
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  have : Algebra.IsPushout k k' K K' := w489992.symm
  have : FiniteDimensional k (w097822 k K) := ((hFG k K).2 hK).1
  have : FiniteDimensional k' (w097822 k' K') := ((hFG k' K').2 w528654).1
  have hg' : w782387 k' K' (Module.finrank k' (w097822 k' K')) :=
    ((hFG k' K').1 _).2 ⟨w528654, rfl⟩
  have w333139 : Module.finrank k (w097822 k K) = g := (((hFG k K).1 g).1 hg).2
  have h1 : g ≤ Module.finrank k' (w097822 k' K') := w333139 ▸
    w767420.v259755 (KaehlerDifferential.isBaseChange k k' K K') _ _
      fun ω hω => w767420.v489398 ω hω
  obtain ⟨⟨φ, hφ⟩, w264725⟩ := hg
  obtain ⟨w592256, w775527, w000881⟩ := w264725 φ hφ
  obtain ⟨w046262, w237745⟩ := w795580 φ w592256
  have hφ' : algebraMap K K' φ ∉ (algebraMap k' K').range := by
    rintro ⟨c, hc⟩
    exact w046262 (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨_, _, w597734⟩ := hg'.2 _ hφ'
  set g' := Module.finrank k' (w097822 k' K')
  have hn : 0 < Module.finrank (IntermediateField.adjoin k {φ}) K := Module.finrank_pos
  obtain ⟨m, hm, hm', w575453⟩ :=
    (w000881.and (w597734.and (Filter.eventually_ge_atTop (g + g' + 1)))).exists
  rw [w237745] at hm'
  have hmn : m ≤ m * Module.finrank (IntermediateField.adjoin k {φ}) K :=
    Nat.le_mul_of_pos_right m hn
  have : FiniteDimensional k (w705092.w146028 k φ m) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k' (w705092.w146028 k' (algebraMap K K' φ) m) :=
    Module.finite_of_finrank_pos (by omega)
  have h2 := w767420.v259755
    (Algebra.IsPushout.out (R := k) (S := k') (R' := K) (S' := K'))
    (w705092.w146028 k φ m) (w705092.w146028 k' (algebraMap K K' φ) m)
    fun f hf => w767420.v798554 φ m f hf
  have : g' = g := by
    change _ ≤ Module.finrank k' (w705092.w146028 k' (algebraMap K K' φ) m) at h2
    omega
  exact this ▸ hg'

end w439130.w285463
