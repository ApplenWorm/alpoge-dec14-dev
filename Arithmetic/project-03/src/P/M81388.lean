import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w665558

open IsLocalRing TensorProduct

def w211859 (M : v827334) (Γ : w233111 M) (O' : Type) [CommRing O'] [Algebra M.O O'] :
    Subalgebra O' (O' ⊗[M.O] M.K) :=
  Algebra.adjoin O'
    ((Algebra.TensorProduct.includeRight : M.K →ₐ[M.O] O' ⊗[M.O] M.K) '' (Γ.V : Set M.K))

theorem w392117 (M : v827334) (Γ : w233111 M)
    (hF : ∀ a : M.F, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range)
    (w107972 : ∀ f : M.K, ∃ a : M.F, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a))
    (π : M.O) (hπ : Irreducible π) (f : M.K) (hf : f ∈ Γ.V) (h0 : Γ.ρ ⟨f, hf⟩ = 0) :
    ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  classical
  set v := Γ.V.valuation with w573381
  have w247376 : ¬ IsUnit (⟨f, hf⟩ : Γ.V) := fun hu => by
    have := hu.map Γ.ρ
    rw [h0] at this
    exact not_isUnit_zero this
  have hlt : v f < 1 := by
    have := (Γ.V.valuation_lt_one_iff ⟨f, hf⟩).mp ((IsLocalRing.mem_maximalIdeal _).mpr w247376)
    simpa using this
  obtain ⟨a, ha⟩ := w107972 f
  have w611282 : algebraMap M.F M.K a ∈ Γ.V :=
    (Γ.V.valuation_le_one_iff _).mp (ha ▸ hlt.le)
  obtain ⟨b, rfl⟩ := (hF a).mp w611282
  have hb : algebraMap M.F M.K (algebraMap M.O M.F b) = algebraMap M.O M.K b :=
    (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm
  rw [hb] at ha
  let φ : M.O →+* Γ.V := (algebraMap M.O M.K).codRestrict Γ.V Γ.base
  have w367314 : b ∈ maximalIdeal M.O := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := (Γ.V.valuation_eq_one_iff (φ b)).mp (hu.map φ)
    have h2 : ((φ b : Γ.V) : M.K) = algebraMap M.O M.K b := rfl
    rw [h2, ← ha] at h1
    exact absurd h1 hlt.ne
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.mem_span_singleton'] at w367314
  obtain ⟨c, rfl⟩ := w367314
  have hle : v f ≤ v (algebraMap M.O M.K π) := by
    rw [ha, map_mul, map_mul]
    calc v (algebraMap M.O M.K c) * v (algebraMap M.O M.K π)
        ≤ 1 * v (algebraMap M.O M.K π) := by
          gcongr
          exact Γ.V.valuation_le_one ⟨_, Γ.base c⟩
      _ = v (algebraMap M.O M.K π) := one_mul _
  obtain ⟨g, hg⟩ := (Γ.V.valuation_le_iff _ _).mp hle
  exact ⟨g, g.2, by rw [← hg, mul_comm]⟩

theorem w379843 (M : v827334) (Γ : w233111 M) (π : M.O) (hπ : Irreducible π) {d : ℕ}
    (f : Fin d → M.K) (hf : ∀ i, f i ∈ Γ.V)
    (hind : LinearIndependent M.v760515 fun i => Γ.ρ ⟨f i, hf i⟩) (k : ℕ) (c : Fin d → M.O)
    (g : M.K) (hg : g ∈ Γ.V)
    (h : ∑ i, algebraMap M.O M.K (c i) * f i = algebraMap M.O M.K π ^ k * g) :
    ∀ i, π ^ k ∣ c i := by
  induction k generalizing c g with
  | zero => intro i; simp
  | succ k ih =>
    have hinj : Function.Injective (algebraMap M.O M.K) := by
      rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
      exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
    have hV : (∑ i, (⟨algebraMap M.O M.K (c i), Γ.base (c i)⟩ : Γ.V) * ⟨f i, hf i⟩) =
        (⟨algebraMap M.O M.K π, Γ.base π⟩ : Γ.V) ^ (k + 1) * ⟨g, hg⟩ := by
      apply Subtype.ext
      have e := map_sum Γ.V.subtype
        (fun i => (⟨algebraMap M.O M.K (c i), Γ.base (c i)⟩ : Γ.V) * ⟨f i, hf i⟩) Finset.univ
      simp only [map_mul] at e
      rw [show ((∑ i, (⟨algebraMap M.O M.K (c i), Γ.base (c i)⟩ : Γ.V) * ⟨f i, hf i⟩ : Γ.V) : M.K)
        = Γ.V.subtype (∑ i, (⟨algebraMap M.O M.K (c i), Γ.base (c i)⟩ : Γ.V) * ⟨f i, hf i⟩)
        from rfl, e]
      exact h
    have hρ := congrArg Γ.ρ hV
    simp only [map_sum, map_mul, map_pow, Γ.const,
      (IsLocalRing.residue_eq_zero_iff π).2 hπ.not_isUnit,
      map_zero, zero_pow (Nat.succ_ne_zero k), zero_mul] at hρ
    have hres : ∀ i, IsLocalRing.residue M.O (c i) = 0 := by
      have := Fintype.linearIndependent_iff.1 hind (fun i => IsLocalRing.residue M.O (c i))
      exact this (by simpa only [Algebra.smul_def] using hρ)
    have hmem : ∀ i, ∃ a : M.O, c i = π * a := by
      intro i
      have hm : c i ∈ IsLocalRing.maximalIdeal M.O :=
        (IsLocalRing.residue_eq_zero_iff (c i)).1 (hres i)
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      exact ⟨a, by rw [← ha, mul_comm]⟩
    choose c' hc' using hmem
    have w485110 : algebraMap M.O M.K π ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 hπ.ne_zero
    have h' : ∑ i, algebraMap M.O M.K (c' i) * f i = algebraMap M.O M.K π ^ k * g := by
      apply mul_left_cancel₀ w485110
      rw [Finset.mul_sum, ← mul_assoc, ← pow_succ', ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc' i, map_mul, mul_assoc]
    intro i
    rw [hc' i, pow_succ']
    exact mul_dvd_mul_left π (ih c' g hg h' i)

theorem w055879 (O : Type) [CommRing O] (π : O) (c : ℕ → O)
    (hc : ∀ k, π ^ k ∣ c (k + 1) - c k) {m n : ℕ} (hmn : m ≤ n) : π ^ m ∣ c n - c m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 : π ^ m ∣ c (n + 1) - c n := (pow_dvd_pow π hmn).trans (hc n)
    have h2 : c (n + 1) - c m = (c (n + 1) - c n) + (c n - c m) := by ring
    rw [h2]
    exact dvd_add h1 ih

theorem w220243 (O' : Type) [CommRing O'] (x y : O') (m : ℕ) :
    y ∈ (Ideal.span {x} ^ m • ⊤ : Submodule O' O') ↔ ∃ z, y = x ^ m * z := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, mul_comm _ _⟩

theorem w030401 (O O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] (π : O)
    [IsAdicComplete (Ideal.span {algebraMap O O' π}) O'] (c : ℕ → O)
    (hc : ∀ k, π ^ k ∣ c (k + 1) - c k) :
    ∃ α : O', ∀ k : ℕ, ∃ z : O', α - algebraMap O O' (c k) = algebraMap O O' π ^ k * z := by
  have hpre : IsPrecomplete (Ideal.span {algebraMap O O' π}) O' := inferInstance
  obtain ⟨L, hL⟩ := hpre.prec (f := fun n => algebraMap O O' (c n)) (by
    intro m n hmn
    rw [SModEq.comm, SModEq.sub_mem, w220243, ← map_sub]
    obtain ⟨z, hz⟩ := w055879 O π c hc hmn
    exact ⟨algebraMap O O' z, by rw [hz, map_mul, map_pow]⟩)
  refine ⟨L, fun k => ?_⟩
  have h := hL k
  rw [SModEq.comm, SModEq.sub_mem, w220243] at h
  exact h

theorem w139494 (M : v827334) : Module.Flat M.O M.K := by
  have : Module.Flat M.O M.F := IsLocalization.flat M.F (nonZeroDivisors M.O)
  exact Module.Flat.trans M.O M.F M.K

theorem w512679 (M : v827334) : Algebra.IsPushout M.O M.F M.K M.K := by
  have : IsLocalization (Algebra.algebraMapSubmonoid M.K (nonZeroDivisors M.O)) M.K := by
    apply IsLocalization.of_le_isUnit
    rintro _ ⟨s, hs, rfl⟩
    refine IsUnit.mk0 _ ?_
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)
  exact (Algebra.isPushout_of_isLocalization (nonZeroDivisors M.O) M.F M.K M.K).symm

theorem w300077 (M : v827334) (w815512 : v775441) (O' : Type) [CommRing O'] [IsDomain O']
    [Algebra M.O O'] (hff : Module.FaithfullyFlat M.O O') : IsDomain (O' ⊗[M.O] M.K) := by
  classical
  have := hff
  have hinj : Function.Injective (algebraMap M.O (FractionRing O')) := by
    have : FaithfulSMul M.O O' := Module.FaithfullyFlat.faithfulSMul
    rw [IsScalarTower.algebraMap_eq M.O O' (FractionRing O')]
    exact (IsFractionRing.injective O' (FractionRing O')).comp
      (FaithfulSMul.algebraMap_injective M.O O')
  let _ : Algebra M.F (FractionRing O') := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower M.O M.F (FractionRing O') :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hinj x).symm
  have : IsDomain (FractionRing O' ⊗[M.F] M.K) :=
    w815512 M.F M.K M.function.1 M.function (FractionRing O')
  have : Module.Flat M.O M.K := w139494 M
  have := w512679 M
  let e1 : O' ⊗[M.O] M.K →ₐ[M.O] FractionRing O' ⊗[M.O] M.K :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom M.O O' (FractionRing O')) (AlgHom.id M.O M.K)
  have he1 : Function.Injective e1 :=
    Module.Flat.rTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom M.O O' (FractionRing O')).toLinearMap
      (IsFractionRing.injective O' (FractionRing O'))
  let e2 := (Algebra.TensorProduct.cancelBaseChange M.O M.F M.F (FractionRing O') M.K).symm
  let w694113 : FractionRing O' ⊗[M.F] (M.F ⊗[M.O] M.K) ≃ₐ[M.F] FractionRing O' ⊗[M.F] M.K :=
    Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.IsPushout.equiv M.O M.F M.K M.K)
  exact Function.Injective.isDomain ((w694113.toRingHom.comp e2.toRingHom).comp e1.toRingHom)
    (w694113.injective.comp (e2.injective.comp he1))

theorem w976207 (O K O' : Type) [CommRing O] [CommRing K] [Algebra O K] [CommRing O']
    [Algebra O O'] [IsNoetherianRing O'] (B : Subalgebra O K) (hB : Algebra.FiniteType O B) :
    IsNoetherianRing (Algebra.adjoin O'
      ((Algebra.TensorProduct.includeRight : K →ₐ[O] O' ⊗[O] K) '' (B : Set K))) := by
  classical
  obtain ⟨s, hs⟩ := hB.out
  set ι : K →ₐ[O] O' ⊗[O] K := Algebra.TensorProduct.includeRight
  have hBs : Algebra.adjoin O (B.val '' (s : Set B)) = B := by
    rw [Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
  have heq : Algebra.adjoin O' (ι '' (B : Set K)) =
      Algebra.adjoin O' (ι '' (B.val '' (s : Set B))) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_mono ?_))
    · rintro _ ⟨b, hb, rfl⟩
      rw [← hBs] at hb
      induction hb using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      | algebraMap r =>
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O O' (O' ⊗[O] K)]
        exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    · rintro _ ⟨b, -, rfl⟩
      exact b.2
  rw [heq]
  have : Algebra.FiniteType O' (Algebra.adjoin O' (ι '' (B.val '' (s : Set B)))) := by
    rw [← Subalgebra.fg_iff_finiteType]
    rw [← Set.image_comp, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  exact Algebra.FiniteType.isNoetherianRing O' _

theorem w938070 (M : v827334) (Γ : w233111 M) (O' : Type) [CommRing O'] [Algebra M.O O']
    (B : Subalgebra M.O M.K)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ B, Γ.V.valuation s = 1 ∧ s * f ∈ B) (x : O' ⊗[M.O] M.K)
    (hx : x ∈ w211859 M Γ O') :
    ∃ s ∈ Algebra.adjoin O'
        ((Algebra.TensorProduct.includeRight : M.K →ₐ[M.O] O' ⊗[M.O] M.K) '' (B : Set M.K)),
      (∃ u ∈ w211859 M Γ O', s * u = 1) ∧ s * x ∈ Algebra.adjoin O'
        ((Algebra.TensorProduct.includeRight : M.K →ₐ[M.O] O' ⊗[M.O] M.K) '' (B : Set M.K)) := by
  set ι : M.K →ₐ[M.O] O' ⊗[M.O] M.K := Algebra.TensorProduct.includeRight
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨s, hs, w573381, w827350⟩ := hloc f hf
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at w573381
    have hinv : s⁻¹ ∈ Γ.V := by
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, w573381, inv_one]
    refine ⟨ι s, Algebra.subset_adjoin ⟨s, hs, rfl⟩,
      ⟨ι s⁻¹, Algebra.subset_adjoin ⟨s⁻¹, hinv, rfl⟩, ?_⟩, ?_⟩
    · rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
    · rw [← map_mul]
      exact Algebra.subset_adjoin ⟨_, w827350, rfl⟩
  | algebraMap r =>
    exact ⟨1, one_mem _, ⟨1, one_mem _, one_mul 1⟩, by
      rw [one_mul]; exact Subalgebra.algebraMap_mem _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, ⟨u, hu, w905690⟩, hsx⟩ := hx
    obtain ⟨t, ht, ⟨w, hw, w895881⟩, w722735⟩ := hy
    refine ⟨s * t, mul_mem hs ht, ⟨u * w, mul_mem hu hw, ?_⟩, ?_⟩
    · rw [mul_mul_mul_comm, w905690, w895881, one_mul]
    · have : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
      rw [this]
      exact add_mem (mul_mem ht hsx) (mul_mem hs w722735)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, ⟨u, hu, w905690⟩, hsx⟩ := hx
    obtain ⟨t, ht, ⟨w, hw, w895881⟩, w722735⟩ := hy
    refine ⟨s * t, mul_mem hs ht, ⟨u * w, mul_mem hu hw, ?_⟩, ?_⟩
    · rw [mul_mul_mul_comm, w905690, w895881, one_mul]
    · rw [mul_mul_mul_comm]
      exact mul_mem hsx w722735

theorem w610835 (M : v827334) (Γ : w233111 M) (w226095 : w617566)
    (hloc : ∀ c ∈ M.w961102, (c.1 : Set M.K) ⊆ Γ.V →
      ∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1)
    (O' : Type) [CommRing O'] [IsNoetherianRing O'] [Algebra M.O O'] :
    IsNoetherianRing (w211859 M Γ O') := by
  classical
  obtain ⟨c, hc, w093242, -⟩ := Γ.w630204
  obtain ⟨-, -, hft, -⟩ := w226095 M.O M.K c.1 c.2 (M.atlas.w667821 c hc)
  have w595136 := w976207 M.O M.K O' c.1 hft
  set w744651 := Algebra.adjoin O'
    ((Algebra.TensorProduct.includeRight : M.K →ₐ[M.O] O' ⊗[M.O] M.K) '' (c.1 : Set M.K))
    with w404670
  have hle : w744651 ≤ w211859 M Γ O' := Algebra.adjoin_mono (Set.image_mono w093242)
  let _ : Algebra w744651 (w211859 M Γ O') := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let S : Submonoid w744651 :=
    (IsUnit.submonoid (w211859 M Γ O')).comap (algebraMap w744651 (w211859 M Γ O'))
  have : IsLocalization S (w211859 M Γ O') := by
    rw [isLocalization_iff]
    refine ⟨fun y => y.2, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
    · obtain ⟨s, hs, ⟨u, hu, w905690⟩, hsx⟩ :=
        w938070 M Γ O' c.1 (hloc c hc w093242) z.1 z.2
      refine ⟨(⟨_, hsx⟩, ⟨⟨s, hs⟩, ?_⟩), ?_⟩
      · show IsUnit (algebraMap w744651 (w211859 M Γ O') ⟨s, hs⟩)
        refine IsUnit.of_mul_eq_one ⟨u, hu⟩ (Subtype.ext ?_)
        exact w905690
      · apply Subtype.ext
        show z.1 * s = s * z.1
        exact mul_comm _ _
    · have := (Subalgebra.inclusion_injective hle) h
      rw [this]
  exact IsLocalization.isNoetherianRing S _ w595136

theorem w436812 (M : v827334) (O' : Type) [CommRing O'] [IsLocalRing O'] [Algebra M.O O']
    (w428092 : (maximalIdeal M.O).map (algebraMap M.O O') = maximalIdeal O') :
    IsLocalHom (algebraMap M.O O') := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have hm : algebraMap M.O O' a ∈ maximalIdeal O' :=
    w428092 ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).2 h)
  exact (mem_maximalIdeal _).1 hm ha

theorem w033947 (M : v827334) (O' : Type) [CommRing O'] [IsLocalRing O'] [Algebra M.O O']
    (w428092 : (maximalIdeal M.O).map (algebraMap M.O O') = maximalIdeal O')
    (w692779 : ∀ y : O', ∃ x, y - algebraMap M.O O' x ∈ maximalIdeal O') :
    ∃ f : O' →+* M.v760515, ∀ a, f (algebraMap M.O O' a) = residue M.O a := by
  have := w436812 M O' w428092
  have hb : Function.Bijective (ResidueField.map (algebraMap M.O O')) := by
    refine ⟨(ResidueField.map _).injective, fun z => ?_⟩
    obtain ⟨y, rfl⟩ := residue_surjective z
    obtain ⟨x, hx⟩ := w692779 y
    refine ⟨residue M.O x, ?_⟩
    rw [ResidueField.map_residue]
    refine Ideal.Quotient.eq.2 ?_
    rw [← neg_sub]
    exact neg_mem hx
  let e := RingEquiv.ofBijective _ hb
  refine ⟨e.symm.toRingHom.comp (residue O'), fun a => ?_⟩
  show e.symm (residue O' (algebraMap M.O O' a)) = residue M.O a
  exact e.symm_apply_eq.2 (ResidueField.map_residue _ a).symm

theorem w267375 (M : v827334) (Γ : w233111 M) (O' : Type) [CommRing O'] [IsLocalRing O']
    [Algebra M.O O'] (w428092 : (maximalIdeal M.O).map (algebraMap M.O O') = maximalIdeal O')
    (w692779 : ∀ y : O', ∃ x, y - algebraMap M.O O' x ∈ maximalIdeal O') (π : M.O)
    (hπ : Irreducible π) (S : Subalgebra M.O M.K) (hS : ∀ x ∈ S, x ∈ Γ.V) :
    ∃ ψ : O' ⊗[M.O] S →+* Γ.L, ψ (algebraMap O' (O' ⊗[M.O] S) (algebraMap M.O O' π)) = 0 := by
  obtain ⟨f, hf⟩ := w033947 M O' w428092 w692779
  let _ : Algebra M.O Γ.L := ((algebraMap M.v760515 Γ.L).comp (residue M.O)).toAlgebra
  let F : O' →ₐ[M.O] Γ.L :=
    { (algebraMap M.v760515 Γ.L).comp f with
      commutes' := fun a => by
        show algebraMap M.v760515 Γ.L (f (algebraMap M.O O' a)) = algebraMap M.v760515 Γ.L (residue M.O a)
        rw [hf] }
  let G : S →ₐ[M.O] Γ.L :=
    { toFun := fun v => Γ.ρ ⟨v.1, hS _ v.2⟩
      map_one' := Γ.ρ.map_one
      map_mul' := fun x y => Γ.ρ.map_mul ⟨_, hS _ x.2⟩ ⟨_, hS _ y.2⟩
      map_zero' := Γ.ρ.map_zero
      map_add' := fun x y => Γ.ρ.map_add ⟨_, hS _ x.2⟩ ⟨_, hS _ y.2⟩
      commutes' := fun a => Γ.const a }
  refine ⟨(Algebra.TensorProduct.lift F G fun _ _ => Commute.all _ _).toRingHom, ?_⟩
  show Algebra.TensorProduct.lift F G _ (algebraMap M.O O' π ⊗ₜ 1) = 0
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  show algebraMap M.v760515 Γ.L (f (algebraMap M.O O' π)) = 0
  rw [hf, (residue_eq_zero_iff π).2 ((mem_maximalIdeal π).2 hπ.not_isUnit), map_zero]


theorem w934069 (M : v827334) (Γ : w233111 M) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra M.O O'] (hff : Module.FaithfullyFlat M.O O')
    (w428092 : (maximalIdeal M.O).map (algebraMap M.O O') = maximalIdeal O')
    (w692779 : ∀ y : O', ∃ x, y - algebraMap M.O O' x ∈ maximalIdeal O') (π : M.O)
    (hπ : Irreducible π) :
    ¬ IsUnit (algebraMap O' (w211859 M Γ O') (algebraMap M.O O' π)) := by
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra M.O M.K, (S : Set M.K) = Γ.V :=
    ⟨{ Γ.V.toSubring with algebraMap_mem' := Γ.base }, rfl⟩
  obtain ⟨ψ, hψ⟩ := w267375 M Γ O' w428092 w692779 π hπ S fun x hx => (Set.ext_iff.1 hS x).1 hx
  have := hff.toFlat
  let j : O' ⊗[M.O] S →ₐ[O'] O' ⊗[M.O] M.K := Algebra.TensorProduct.map (AlgHom.id O' O') S.val
  have hjl : (j : O' ⊗[M.O] S → O' ⊗[M.O] M.K) = S.val.toLinearMap.lTensor O' := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [j]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hj : Function.Injective j := by
    rw [hjl]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hT : w211859 M Γ O' ≤ j.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, w573381, rfl⟩
    exact ⟨1 ⊗ₜ ⟨v, (Set.ext_iff.1 hS v).2 w573381⟩, by simp [j]⟩
  rintro ⟨u, hu⟩
  obtain ⟨s, hs⟩ := hT (u⁻¹ : (w211859 M Γ O')ˣ).1.2
  change j s = _ at hs
  have h1 := congrArg Subtype.val u.mul_inv
  rw [hu] at h1
  have h3 : j (algebraMap O' _ (algebraMap M.O O' π) * s) = j 1 := by
    rw [map_mul, AlgHom.commutes, hs, map_one]
    exact h1
  have h4 := congrArg ψ (hj h3)
  rw [map_mul, hψ, zero_mul, map_one] at h4
  exact zero_ne_one h4

theorem w438184 (M : v827334) (Γ : w233111 M) (O' : Type) [CommRing O'] [Algebra M.O O']
    (hff : Module.FaithfullyFlat M.O O') (π : M.O)
    (hK : ∀ ξ : O' ⊗[M.O] M.K, (∀ k : ℕ, ∃ η ∈ w211859 M Γ O',
      ξ = algebraMap M.O (O' ⊗[M.O] M.K) π ^ k * η) → ξ = 0)
    {d : ℕ} (f : Fin d → M.K) (hf : ∀ i, f i ∈ Γ.V) (w : M.K) (α : Fin d → O')
    (hα : ∀ k : ℕ, ∃ c : Fin d → M.O,
      (∀ i, ∃ z : O', α i - algebraMap M.O O' (c i) = algebraMap M.O O' π ^ k * z) ∧
      ∃ g ∈ Γ.V, w - ∑ i, algebraMap M.O M.K (c i) * f i = algebraMap M.O M.K π ^ k * g) :
    w ∈ Submodule.span M.F (Set.range f) := by
  have := hff
  have hξ : (1 : O') ⊗ₜ[M.O] w - ∑ i, α i ⊗ₜ[M.O] f i = 0 := by
    apply hK
    intro k
    obtain ⟨c, hc, g, hg, hw⟩ := hα k
    choose z hz using hc
    refine ⟨(1 : O') ⊗ₜ[M.O] g - ∑ i, z i ⊗ₜ[M.O] f i, ?_, ?_⟩
    · have hV : ∀ v ∈ Γ.V, (1 : O') ⊗ₜ[M.O] v ∈ w211859 M Γ O' := fun v w573381 =>
        Algebra.subset_adjoin ⟨v, w573381, rfl⟩
      refine Subalgebra.sub_mem _ (hV g hg) (Subalgebra.sum_mem _ fun i _ => ?_)
      have e : z i ⊗ₜ[M.O] f i = z i • ((1 : O') ⊗ₜ[M.O] f i) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact Subalgebra.smul_mem _ (hV _ (hf i)) _
    · have hα' : ∀ i, α i = c i • (1 : O') + π ^ k • z i := fun i => by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_pow, ← hz i]
        ring
      have hw' : w = ∑ i, c i • f i + π ^ k • g := by
        rw [Algebra.smul_def (π ^ k) g, map_pow, ← hw]
        simp only [Algebra.smul_def]
        ring
      rw [← map_pow, ← Algebra.smul_def]
      simp only [hα', add_tmul, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, smul_tmul']
      rw [hw', tmul_add, tmul_sum]
      simp only [smul_tmul]
      abel
  have hsum : (1 : O') ⊗ₜ[M.O] w = ∑ i, α i ⊗ₜ[M.O] f i := sub_eq_zero.1 hξ
  have h1 := congrArg
    (LinearMap.lTensor O' ((Submodule.span M.F (Set.range f)).restrictScalars M.O).mkQ) hsum
  simp only [LinearMap.lTensor_tmul, map_sum, Submodule.mkQ_apply] at h1
  have hq : ∀ i, (Submodule.Quotient.mk (f i) :
      M.K ⧸ (Submodule.span M.F (Set.range f)).restrictScalars M.O) = 0 := fun i =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
  simp only [hq, tmul_zero, Finset.sum_const_zero] at h1
  rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h1
  exact h1

theorem w572328 (M : v827334) (Γ : w233111 M) (π : M.O)
    (w441061 : ∀ (f : M.K) (hf : f ∈ Γ.V), Γ.ρ ⟨f, hf⟩ = 0 →
      ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g)
    (hπ : π ≠ 0) (E : Submodule M.F M.K) {d : ℕ} (f : Fin d → M.K) (hf : ∀ i, f i ∈ Γ.V)
    (hfE : ∀ i, f i ∈ E)
    (w477261 : ∀ (g : M.K) (hg : g ∈ Γ.V), g ∈ E →
      Γ.ρ ⟨g, hg⟩ ∈ Submodule.span M.v760515 (Set.range fun i => Γ.ρ ⟨f i, hf i⟩))
    (g : M.K) (hgV : g ∈ Γ.V) (w090448 : g ∈ E) :
    ∃ (b : Fin d → M.O) (g' : M.K), g' ∈ Γ.V ∧ g' ∈ E ∧
      g - ∑ i, algebraMap M.O M.K (b i) * f i = algebraMap M.O M.K π * g' := by
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun M.v760515).1 (w477261 g hgV w090448)
  choose b hb using fun i => IsLocalRing.residue_surjective (l i)
  have w662974 : ∑ i, algebraMap M.O M.K (b i) * f i ∈ Γ.V :=
    Γ.V.toSubring.sum_mem fun i _ => Γ.V.mul_mem _ _ (Γ.base (b i)) (hf i)
  have w223575 : g - ∑ i, algebraMap M.O M.K (b i) * f i ∈ Γ.V := Γ.V.sub_mem hgV w662974
  have hρ : Γ.ρ ⟨_, w223575⟩ = 0 := by
    have e : (⟨_, w223575⟩ : Γ.V) =
        ⟨g, hgV⟩ - ∑ i, (⟨_, Γ.base (b i)⟩ : Γ.V) * ⟨f i, hf i⟩ := by
      ext
      simp
    rw [e, map_sub, map_sum, ← hl, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Γ.const, hb, Algebra.smul_def]
  obtain ⟨g', w401653, hg'⟩ := w441061 _ w223575 hρ
  refine ⟨b, g', w401653, ?_, hg'⟩
  have w387345 : ∀ (a : M.O) (x : M.K), algebraMap M.O M.K a * x = algebraMap M.O M.F a • x := by
    intro a x
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have w036893 : g - ∑ i, algebraMap M.O M.K (b i) * f i ∈ E :=
    E.sub_mem w090448 (E.sum_mem fun i _ => by rw [w387345]; exact E.smul_mem _ (hfE i))
  have w260178 : algebraMap M.O M.F π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hπ
  have e : g' = (algebraMap M.O M.F π)⁻¹ • (algebraMap M.O M.F π • g') := by
    rw [smul_smul, inv_mul_cancel₀ w260178, one_smul]
  rw [e, ← w387345, ← hg']
  exact E.smul_mem _ w036893

theorem w665639 (M : v827334) (Γ : w233111 M) (π : M.O)
    (w441061 : ∀ (f : M.K) (hf : f ∈ Γ.V), Γ.ρ ⟨f, hf⟩ = 0 →
      ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g)
    (hπ : π ≠ 0) (E : Submodule M.F M.K) {d : ℕ} (f : Fin d → M.K) (hf : ∀ i, f i ∈ Γ.V)
    (hfE : ∀ i, f i ∈ E)
    (w477261 : ∀ (g : M.K) (hg : g ∈ Γ.V), g ∈ E →
      Γ.ρ ⟨g, hg⟩ ∈ Submodule.span M.v760515 (Set.range fun i => Γ.ρ ⟨f i, hf i⟩))
    (w : M.K) (hwV : w ∈ Γ.V) (w105981 : w ∈ E) :
    ∃ c : ℕ → Fin d → M.O, (∀ k i, π ^ k ∣ c (k + 1) i - c k i) ∧
      ∀ k : ℕ, ∃ g ∈ Γ.V,
        w - ∑ i, algebraMap M.O M.K (c k i) * f i = algebraMap M.O M.K π ^ k * g := by
  choose! B G w148780 hGE hG using w572328 M Γ π w441061 hπ E f hf hfE w477261
  have hseq : ∀ k : ℕ, G^[k] w ∈ Γ.V ∧ G^[k] w ∈ E := by
    intro k
    induction k with
    | zero => exact ⟨hwV, w105981⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨w148780 _ ih.1 ih.2, hGE _ ih.1 ih.2⟩
  refine ⟨fun k i => ∑ j ∈ Finset.range k, π ^ j * B (G^[j] w) i, ?_, ?_⟩
  · intro k i
    simp only [Finset.sum_range_succ, add_sub_cancel_left]
    exact dvd_mul_right _ _
  · intro k
    refine ⟨G^[k] w, (hseq k).1, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hG _ (hseq k).1 (hseq k).2
      have e : ∑ i, algebraMap M.O M.K (∑ j ∈ Finset.range (k + 1), π ^ j * B (G^[j] w) i) * f i
          = ∑ i, algebraMap M.O M.K (∑ j ∈ Finset.range k, π ^ j * B (G^[j] w) i) * f i +
            algebraMap M.O M.K π ^ k * ∑ i, algebraMap M.O M.K (B (G^[k] w) i) * f i := by
        simp only [Finset.sum_range_succ, map_add, map_mul, map_pow, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [e, Function.iterate_succ_apply', pow_succ, mul_assoc, ← h1, sub_add_eq_sub_sub, ih]
      ring

theorem w536062 (M : v827334) (Γ : w233111 M) (π : M.O) (hπ : Irreducible π) {ι : Type}
    [Fintype ι] (f : ι → M.K) (hf : ∀ i, f i ∈ Γ.V)
    (hind : LinearIndependent M.v760515 fun i => Γ.ρ ⟨f i, hf i⟩) : LinearIndependent M.F f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors M.O) Finset.univ a
  choose c hc using fun j => hb j (Finset.mem_univ j)
  have hsum : ∑ j, algebraMap M.O M.K (c j) * f j = 0 := by
    calc ∑ j, algebraMap M.O M.K (c j) * f j = ∑ j, ((b : M.O) • a j) • f j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hc j, ← Algebra.smul_def]
      _ = (b : M.O) • ∑ j, a j • f j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => smul_assoc _ _ _
      _ = 0 := by rw [ha, smul_zero]
  let e := Fintype.equivFin ι
  have w157548 : ∀ k : ℕ, ∀ j, π ^ k ∣ c j := by
    intro k j
    have h := w379843 M Γ π hπ (fun m => f (e.symm m)) (fun m => hf _)
      (hind.comp _ e.symm.injective) k (fun m => c (e.symm m)) 0 (zero_mem _) (by
        rw [mul_zero, e.symm.sum_comp (fun j => algebraMap M.O M.K (c j) * f j)]
        exact hsum)
    simpa using h (e j)
  have hc0 : c i = 0 := by
    have h1 := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {π})
      (by rw [Ne, Ideal.span_singleton_eq_top]; exact hπ.not_isUnit)
    have hm : c i ∈ ⨅ k : ℕ, Ideal.span {π} ^ k := by
      refine Ideal.mem_iInf.2 fun k => ?_
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.2 (w157548 k i)
    rwa [h1, Ideal.mem_bot] at hm
  have h0 : (b : M.O) • a i = 0 := by rw [← hc i, hc0, map_zero]
  rw [Algebra.smul_def] at h0
  exact (mul_eq_zero.1 h0).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)

theorem w588058 (M : v827334) (Γ : w233111 M) (π : M.O) (hπ : Irreducible π)
    (E : Submodule M.F M.K) (hE : FiniteDimensional M.F E) :
    ∃ (d : ℕ) (f : Fin d → M.K) (hf : ∀ i, f i ∈ Γ.V), (∀ i, f i ∈ E) ∧
      LinearIndependent M.v760515 (fun i => Γ.ρ ⟨f i, hf i⟩) ∧
      ∀ (g : M.K) (hg : g ∈ Γ.V), g ∈ E →
        Γ.ρ ⟨g, hg⟩ ∈ Submodule.span M.v760515 (Set.range fun i => Γ.ρ ⟨f i, hf i⟩) := by
  classical
  have := hE
  obtain ⟨t, w082701, w477261, hli⟩ := exists_linearIndependent M.v760515
    {x : Γ.L | ∃ g, ∃ hg : g ∈ Γ.V, g ∈ E ∧ Γ.ρ ⟨g, hg⟩ = x}
  choose ℓ w003680 w021025 w788058 using fun x : t => w082701 x.2
  have w022724 : LinearIndependent M.F ℓ := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    refine w536062 M Γ π hπ (fun i : s => ℓ i.1) (fun i => w003680 _) ?_
    have h := hli.comp (fun i : s => i.1) Subtype.val_injective
    convert h using 1
    funext i
    exact w788058 i.1
  have w215942 : LinearIndependent M.F (fun x : t => (⟨ℓ x, w021025 x⟩ : E)) :=
    LinearIndependent.of_comp E.subtype w022724
  have : Finite t := w215942.finite
  have := Fintype.ofFinite t
  let e := Fintype.equivFin t
  refine ⟨Fintype.card t, fun i => ℓ (e.symm i), fun i => w003680 _, fun i => w021025 _, ?_, ?_⟩
  · have h := hli.comp e.symm e.symm.injective
    convert h using 1
    funext i
    exact w788058 _
  · intro g hg w090448
    have hr : Set.range (fun i => Γ.ρ ⟨ℓ (e.symm i), w003680 _⟩) = t := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only
        rw [w788058]
        exact (e.symm i).2
      · intro hx
        exact ⟨e ⟨x, hx⟩, by simp [w788058]⟩
    rw [hr, w477261]
    exact Submodule.subset_span ⟨g, hg, w090448, rfl⟩

theorem w123322 (M : v827334) (Γ : w233111 M) (π : M.O) (hπ : Irreducible π) {d : ℕ}
    (f : Fin d → M.K) (hf : ∀ i, f i ∈ Γ.V)
    (hind : LinearIndependent M.v760515 fun i => Γ.ρ ⟨f i, hf i⟩) (w : M.K) (hw : w ∈ Γ.V)
    (w477261 : w ∈ Submodule.span M.F (Set.range f)) : w ∈ Submodule.span M.O (Set.range f) := by
  classical
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M.F).1 w477261
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors M.O) Finset.univ a
  choose c hc using fun i => hb i (Finset.mem_univ i)
  have w055743 : (b : M.O) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  obtain ⟨m, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w055743 hπ
  have hsum : ∑ i, algebraMap M.O M.K (c i) * f i =
      algebraMap M.O M.K π ^ m * (algebraMap M.O M.K (u : M.O) * ∑ i, a i • f i) := by
    rw [← map_pow, ← mul_assoc, ← map_mul, mul_comm _ (u : M.O), ← hbu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hc i, Algebra.smul_def, Algebra.smul_def,
      map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc]
  have hg : algebraMap M.O M.K (u : M.O) * ∑ i, a i • f i ∈ Γ.V :=
    Γ.V.mul_mem _ _ (Γ.base _) hw
  choose e he using w379843 M Γ π hπ f hf hind m c _ hg hsum
  have ha : ∀ i, a i = algebraMap M.O M.F (((u⁻¹ : M.Oˣ) : M.O) * e i) := by
    intro i
    have hb' : algebraMap M.O M.F (b : M.O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    apply mul_left_cancel₀ hb'
    rw [← Algebra.smul_def, ← hc i, he i, ← map_mul, hbu, mul_comm (u : M.O), mul_assoc,
      Units.mul_inv_cancel_left]
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun i => ((u⁻¹ : M.Oˣ) : M.O) * e i,
    Finset.sum_congr rfl fun i _ => by rw [ha i, algebraMap_smul]⟩

theorem w274659 (T : Type) [CommRing T] [IsDomain T] [IsNoetherianRing T] (x : T)
    (hx : ¬ IsUnit x) (ξ : T) (h : ∀ k : ℕ, ∃ η, ξ = x ^ k * η) : ξ = 0 := by
  have h1 := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {x})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hm : ξ ∈ ⨅ i : ℕ, Ideal.span {x} ^ i := by
    refine Ideal.mem_iInf.2 fun k => ?_
    obtain ⟨η, rfl⟩ := h k
    rw [Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rwa [h1, Ideal.mem_bot] at hm

theorem w861667 (w815512 : v775441) (w226095 : w617566) (hC : v124744)
    (w319278 : w597018) : v973028 := by
  intro M Γ E N hE hN
  obtain ⟨-, -, w107972, hF, w997551⟩ := w319278 M Γ
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨O', _, _, _, _, hcomp, w428092, hff, w692779⟩ := hC M.O
  obtain ⟨d, f, hf, hfE, hind, w477261⟩ := w588058 M Γ π hπ E hE
  have w441061 := w392117 M Γ hF w107972 π hπ
  have hπ' : maximalIdeal O' = Ideal.span {algebraMap M.O O' π} := by
    rw [← w428092, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ, Ideal.map_span,
      Set.image_singleton]
  have : IsAdicComplete (Ideal.span {algebraMap M.O O' π}) O' := hπ' ▸ hcomp
  have := w300077 M w815512 O' hff
  have := w610835 M Γ w226095 (fun c hc w093242 => (w997551 c hc w093242).1) O'
  have hx := w934069 M Γ O' hff w428092 (fun y => by simpa using w692779 1 y) π hπ
  have hK : ∀ ξ : O' ⊗[M.O] M.K, (∀ k : ℕ, ∃ η ∈ w211859 M Γ O',
      ξ = algebraMap M.O (O' ⊗[M.O] M.K) π ^ k * η) → ξ = 0 := by
    intro ξ hξ
    have w529891 : ((algebraMap O' (w211859 M Γ O') (algebraMap M.O O' π) : w211859 M Γ O') :
        O' ⊗[M.O] M.K) = algebraMap M.O (O' ⊗[M.O] M.K) π :=
      (IsScalarTower.algebraMap_apply M.O O' (O' ⊗[M.O] M.K) π).symm
    have w514293 : ξ ∈ w211859 M Γ O' := by
      obtain ⟨η, hη, e⟩ := hξ 0
      rw [e, pow_zero, one_mul]
      exact hη
    have := w274659 (w211859 M Γ O') _ hx ⟨ξ, w514293⟩ fun k => by
      obtain ⟨η, hη, e⟩ := hξ k
      refine ⟨⟨η, hη⟩, Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, w529891]
      exact e
    exact congrArg Subtype.val this
  have hsub : ∀ w ∈ E, w ∈ Γ.V → w ∈ Submodule.span M.O (Set.range f) := by
    intro w w105981 hwV
    obtain ⟨c, hc, happ⟩ := w665639 M Γ π w441061 hπ.ne_zero E f hf hfE w477261 w hwV w105981
    choose α hα using fun i => w030401 M.O O' π (fun k => c k i) (fun k => hc k i)
    exact w123322 M Γ π hπ f hf hind w hwV
      (w438184 M Γ O' hff π hK f hf w α fun k => ⟨c k, fun i => hα i k, happ k⟩)
  exact (Submodule.fg_span (Set.finite_range f)).of_le fun w hw => hsub w (hN w hw).1 (hN w hw).2

end w665558

theorem w665558 : w214733 := by
  intro w815512 w226095 hC _ w319278
  exact w665558.w861667 w815512 w226095 hC w319278

end w439130.w285463
