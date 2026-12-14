import Mathlib
import R.M88175
import R.M51147
import R.M77137
import R.M66133

open scoped TensorProduct

namespace w947660
namespace w165449

section w060080

private theorem w398446 {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : Type*} [Fintype n]
    (w128421 : Module.Basis n A M) (x : M)
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x = 0) (i : n) :
    w128421.repr x i ∈ IsLocalRing.maximalIdeal A := by
  classical
  obtain ⟨w601501, w051119⟩ : ∃ w601501 : Module.Basis n (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ j, w601501 j = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] w128421 j :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) w128421, fun j => by simp⟩
  have w036682 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have w427030 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, w427030, mul_one]
  have w691744 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x
      = ∑ j : n, IsLocalRing.residue A (w128421.repr x j) • w601501 j := by
    conv_lhs => rw [← w128421.sum_repr x]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [w036682, w051119 j]
  have h2 : w601501.repr ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x) i = 0 := by
    rw [h]
    simp
  rw [w691744, Module.Basis.repr_sum_self] at h2
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact h2

private theorem w262333 {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w427540 : Module.Basis ι A M) (G : ι → M)
    (B' : Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] M))
    (hB' : ∀ i, B' i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] G i) :
    IsLocalRing.residue A (w427540.det G) ≠ 0 := by
  classical
  obtain ⟨w601501, w051119⟩ : ∃ w601501 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ i, w601501 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] w427540 i :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) w427540, fun i => by simp⟩
  have w036682 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have w427030 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, w427030, mul_one]
  have w841431 : ∀ i j : ι, w601501.repr (B' j) i = IsLocalRing.residue A (w427540.toMatrix G i j) := by
    intro i j
    have w462811 : B' j = ∑ l : ι, IsLocalRing.residue A (w427540.repr (G j) l) • w601501 l := by
      rw [hB' j]
      conv_lhs => rw [← w427540.sum_repr (G j)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w036682, w051119 l]
    rw [w462811, Module.Basis.repr_sum_self, Module.Basis.toMatrix_apply]
  have w557112 : w601501.det (⇑B') = IsLocalRing.residue A (w427540.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact w841431 i j
  rw [← w557112]
  exact (w601501.isUnit_det B').ne_zero

private theorem w952727 (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (w128421 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (w347069 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] (z : A) (hz : z ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A z = 0) :
    z ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨w473444, w728162⟩ : ∃ w473444 : Ideal A, w473444 = IsLocalRing.maximalIdeal A * J := ⟨_, rfl⟩
  have w696636 : ∀ c ∈ IsLocalRing.maximalIdeal A, ∀ u ∈ J, c * u ∈ w473444 := by
    intro c hc u hu
    rw [w728162]
    exact Ideal.mul_mem_mul hc hu
  have w227873 : w473444 ≤ J := by
    rw [w728162]
    exact Ideal.mul_le_right
  have w557886 : ∀ (c : A) (x : A ⧸ w473444), c • x = Ideal.Quotient.mk w473444 c * x := by
    intro c x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have w415657 : ∀ c u : A,
      c • (Ideal.Quotient.mk w473444 u) = Ideal.Quotient.mk w473444 (c * u) := by
    intro c u
    rw [w557886, ← map_mul]
  have w401770 : ∀ a ∈ w473444, (Ideal.Quotient.mkₐ A J) a = 0 := by
    intro a ha
    show Ideal.Quotient.mk J a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (w227873 ha)
  let w709331 : (A ⧸ w473444) →ₐ[A] (A ⧸ J) :=
    Ideal.Quotient.liftₐ w473444 (Ideal.Quotient.mkₐ A J) w401770
  let ρ : (A ⧸ w473444) →ₐ[k] (A ⧸ J) := w709331.restrictScalars k
  have w738565 : ∀ a : A, w709331 (Ideal.Quotient.mk w473444 a) = Ideal.Quotient.mk J a := fun _ => rfl
  have w449796 : ∀ a : A, ρ (Ideal.Quotient.mk w473444 a) = Ideal.Quotient.mk J a := fun _ => rfl
  have w580784 : Function.Surjective ρ := by
    intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk w473444 a, w449796 a⟩
  have w812692 : RingHom.ker (ρ : (A ⧸ w473444) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    rw [pow_two]
    refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro u hu v w573381
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      have h1 : Ideal.Quotient.mk J a = 0 := by
        rw [← w449796 a]
        exact RingHom.mem_ker.mp hu
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hb : b ∈ J := by
      have h1 : Ideal.Quotient.mk J b = 0 := by
        rw [← w449796 b]
        exact RingHom.mem_ker.mp w573381
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact w696636 a (w347069 ha) b hb
  have w728137 : ∀ u v : A ⧸ w473444, w709331 u = 0 → w709331 v = 0 → u * v = 0 := by
    intro u v hu w573381
    have hmem : u * v ∈ RingHom.ker (ρ : (A ⧸ w473444) →+* (A ⧸ J)) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hu) (RingHom.mem_ker.mpr w573381)
    rw [w812692] at hmem
    simpa using hmem
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ w473444), ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ w580784 ⟨2, w812692⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ w580784 ⟨2, w812692⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  have w339470 : ∀ c : A ⧸ J, w709331 (σ c) = c := fun c => hσ c
  have w107980 : ∀ a : A,
      w709331 (Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a)) = 0 := by
    intro a
    rw [map_sub, w738565 a, w339470 (Ideal.Quotient.mk J a), sub_self]
  have w361390 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk w473444 (c • a) = c • Ideal.Quotient.mk w473444 a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ w473444)]
  have w057350 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ J)]
  have w081924 : ∀ a b : A,
      Ideal.Quotient.mk w473444 (a + b) - σ (Ideal.Quotient.mk J (a + b))
        = (Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a))
          + (Ideal.Quotient.mk w473444 b - σ (Ideal.Quotient.mk J b)) := by
    intro a b
    simp only [map_add]
    ring
  have w453400 : ∀ (c : k) (a : A),
      Ideal.Quotient.mk w473444 (c • a) - σ (Ideal.Quotient.mk J (c • a))
        = (RingHom.id k) c • (Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a)) := by
    intro c a
    show Ideal.Quotient.mk w473444 (c • a) - σ (Ideal.Quotient.mk J (c • a))
      = c • (Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a))
    rw [w361390 c a, w057350 c a, map_smul, smul_sub]
  have w067397 : ∀ a b : A,
      Ideal.Quotient.mk w473444 (a * b) - σ (Ideal.Quotient.mk J (a * b))
        = a • (Ideal.Quotient.mk w473444 b - σ (Ideal.Quotient.mk J b))
          + b • (Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a)) := by
    intro a b
    have hz2 := w728137 (Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a))
      (Ideal.Quotient.mk w473444 b - σ (Ideal.Quotient.mk J b)) (w107980 a) (w107980 b)
    rw [w557886 a, w557886 b]
    simp only [map_mul]
    linear_combination -hz2
  obtain ⟨w420378, w576652⟩ : ∃ D : Derivation k A (A ⧸ w473444),
      ∀ a : A, D a = Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a) :=
    ⟨Derivation.mk'
      { toFun := fun a => Ideal.Quotient.mk w473444 a - σ (Ideal.Quotient.mk J a)
        map_add' := w081924
        map_smul' := w453400 } w067397, fun _ => rfl⟩
  have w114902 : ∀ a : A,
      w420378.liftKaehlerDifferential (KaehlerDifferential.D k A a) = w420378 a := by
    intro a
    simp [Derivation.liftKaehlerDifferential_comp_D]
  have hcomp : ∀ ω : KaehlerDifferential k A,
      w709331 (w420378.liftKaehlerDifferential ω) = 0 := by
    have w441061 : (⊤ : Submodule A (KaehlerDifferential k A)) ≤
        LinearMap.ker (w709331.toLinearMap.comp w420378.liftKaehlerDifferential) := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro y ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      show w709331 (w420378.liftKaehlerDifferential (KaehlerDifferential.D k A a)) = 0
      rw [w114902 a, w576652 a]
      exact w107980 a
    intro ω
    have h2 := w441061 (Submodule.mem_top : ω ∈ ⊤)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact h2
  have w639332 : ∀ i : n,
      w128421.repr (KaehlerDifferential.D k A z) i ∈ IsLocalRing.maximalIdeal A :=
    fun i => w398446 w128421 (KaehlerDifferential.D k A z) h0 i
  have w836084 : ∀ i : n, ∃ u : A, u ∈ J ∧
      w420378.liftKaehlerDifferential (w128421 i) = Ideal.Quotient.mk w473444 u := by
    intro i
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (w420378.liftKaehlerDifferential (w128421 i))
    refine ⟨u, ?_, hu.symm⟩
    have h1 : w709331 (Ideal.Quotient.mk w473444 u) = 0 := by
      rw [hu]
      exact hcomp (w128421 i)
    rw [w738565 u] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hsum : w420378.liftKaehlerDifferential (KaehlerDifferential.D k A z) = 0 := by
    conv_lhs => rw [← w128421.sum_repr (KaehlerDifferential.D k A z)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, w556180, hu⟩ := w836084 i
    rw [map_smul, hu, w415657, Ideal.Quotient.eq_zero_iff_mem]
    exact w696636 _ (w639332 i) u w556180
  have w025065 : Ideal.Quotient.mk w473444 z
      = w420378.liftKaehlerDifferential (KaehlerDifferential.D k A z) := by
    rw [w114902 z, w576652 z, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have w471838 : Ideal.Quotient.mk w473444 z = 0 := by
    rw [w025065, hsum]
  rw [← w728162]
  exact Ideal.Quotient.eq_zero_iff_mem.mp w471838

private theorem w720228 (k : Type*) [CommRing k] (A : Type*) [CommRing A]
    [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (w128421 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (w000364 : J.FG)
    (w347069 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (w477261 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) := by
  classical
  have w655202 : (IsLocalRing.maximalIdeal A • J : Ideal A)
      = IsLocalRing.maximalIdeal A * J := by
    rw [Ideal.smul_eq_mul]
  refine le_antisymm ?_ ?_
  · have w424931 : J ≤ Ideal.span (Set.range x) ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [w655202]
      intro y hy
      have hy' := w477261 y hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨c, hc⟩ := hy'
      obtain ⟨c', hc'⟩ : ∃ c' : Fin r → A, ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * x i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (x i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (x i),
          KaehlerDifferential.w118734, hc' i]
        exact w347069 (hxJ i)
      have h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y - ∑ i, c' i * x i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have w924582 : y - ∑ i, c' i * x i ∈ J :=
        Submodule.sub_mem _ hy
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxJ i))
      have hsq := w952727 k A w128421 J w347069 _ w924582 h0
      have hrw : y = (y - ∑ i, c' i * x i) + ∑ i, c' i * x i := by ring
      rw [hrw]
      refine Submodule.add_mem _ (Submodule.mem_sup_right hsq) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have w758064 : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have w632446 : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]; exact Submodule.mem_top
      have hz : (1 : A) = 0 := by simp at w632446
      exact one_ne_zero hz
    exact Submodule.le_of_le_smul_of_le_jacobson_bot w000364
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) w758064).ge w424931
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxJ i

private theorem w635300 {S : Type*} [CommRing S] {T₁ T₂ : Type*}
    [CommRing T₁] [CommRing T₂] [Algebra S T₁] [Algebra S T₂] (g₁ d : S)
    [IsLocalization (Submonoid.powers g₁) T₁]
    [IsLocalization (Submonoid.powers (g₁ * d)) T₂] (I J : Ideal S)
    (h : Ideal.map (algebraMap S T₁) I = Ideal.map (algebraMap S T₁) J) :
    Ideal.map (algebraMap S T₂) I = Ideal.map (algebraMap S T₂) J := by
  have hgu : IsUnit (algebraMap S T₂ (g₁ * d)) :=
    IsLocalization.map_units (M := Submonoid.powers (g₁ * d)) T₂
      ⟨g₁ * d, Submonoid.mem_powers _⟩
  rw [map_mul] at hgu
  have w120018 : IsUnit (algebraMap S T₂ g₁) := isUnit_of_mul_isUnit_left hgu
  have w594631 : ∀ y : Submonoid.powers g₁, IsUnit (algebraMap S T₂ (y : S)) := by
    rintro ⟨y, m, rfl⟩
    show IsUnit (algebraMap S T₂ (g₁ ^ m))
    rw [map_pow]
    exact w120018.pow m
  obtain ⟨F, hF⟩ : ∃ F : T₁ →+* T₂, F.comp (algebraMap S T₁) = algebraMap S T₂ :=
    ⟨IsLocalization.lift (M := Submonoid.powers g₁) (S := T₁) w594631,
      RingHom.ext fun x => IsLocalization.lift_eq w594631 x⟩
  calc Ideal.map (algebraMap S T₂) I
      = Ideal.map F (Ideal.map (algebraMap S T₁) I) := by rw [Ideal.map_map, hF]
    _ = Ideal.map F (Ideal.map (algebraMap S T₁) J) := by rw [h]
    _ = Ideal.map (algebraMap S T₂) J := by rw [Ideal.map_map, hF]

private theorem w793653 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (g : S) (T : Type*) [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers g) T]
    (w : ι → S)
    (w557112 : IsUnit (algebraMap S T
      ((v928173 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :
    @Algebra.FormallyEtale (MvPolynomial ι k) T _ _
      (RingHom.toAlgebra
        (MvPolynomial.eval₂Hom ((algebraMap S T).comp (algebraMap k S))
          (fun j : ι => algebraMap S T (w j)))) := by
  classical
  let w979972 : Algebra k T := ((algebraMap S T).comp (algebraMap k S)).toAlgebra
  let w699287 : Algebra (MvPolynomial ι k) T :=
    ((algebraMap S T).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have w297705 : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w271454 : IsScalarTower (MvPolynomial ι k) S T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w512447 : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S T x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have w669648 : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers g)
  have w590465 : Algebra.FormallyEtale (MvPolynomial ι k) T :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S T
  have w220563 : Algebra.FormallySmooth k T :=
    Algebra.FormallySmooth.comp k (MvPolynomial ι k) T
  have hdet' : IsUnit ((v928173 k ι T).det
      fun i : ι => KaehlerDifferential.D k T (algebraMap S T (w i))) := by
    rw [← w257632 k ι S T w]
    exact w557112
  have h := w646281 (v928173 k ι T)
    (fun i : ι => algebraMap S T (w i)) hdet'
  exact h

end w060080

section Criterion

theorem w160303 (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra.FormallySmooth k A] (n : Type*) [Fintype n]
    (b : Module.Basis n A (KaehlerDifferential k A)) (J : Ideal A) (w000364 : J.FG)
    (w347069 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (w477261 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) :=
  w720228 k A b J w000364 w347069 r x hxJ w477261

end Criterion

section NormalForm

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  [IsNoetherianRing S] (I q : Ideal S) [q.IsPrime]

theorem w900541
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = v724479 k ι S i) ∧
      IsUnit (algebraMap S (Localization.Away g)
        ((v928173 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))) := by
  classical
  have w946005 : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization (M := q.primeCompl)
  let w688131 : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have w598010 : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w080684 : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S A x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have w285954 : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have w010322 : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  have w754074 : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← w010322]
    exact Ideal.map_mono hIq
  obtain ⟨w001921, htF⟩ : I.FG := IsNoetherian.noetherian I
  have w298841 : Ideal.span (↑(w001921.image (algebraMap S A)) : Set A)
      = Ideal.map (algebraMap S A) I := by
    rw [Finset.coe_image, ← htF, Ideal.map_span]
  obtain ⟨w775883, w814434, w847326, w332115⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑(w001921.image (algebraMap S A)) : Set A)))
  have w213324 : w775883.Finite :=
    Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) w814434
  let _ : Fintype w775883 := w213324.fintype
  choose pre w249690 w726520 using fun v : w775883 => w814434 v.2
  have w630094 : ∀ v : w775883, ∃ t : S, t ∈ w001921 ∧ algebraMap S A t = pre v := by
    intro v
    have w573381 := w249690 v
    rw [Finset.mem_coe, Finset.mem_image] at w573381
    obtain ⟨t, ht, w082701⟩ := w573381
    exact ⟨t, ht, w082701⟩
  choose w063158 w754916 w764904 using w630094
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card w775883) → S,
      ∀ i, s i = w063158 ((Fintype.equivFin w775883).symm i) := ⟨_, fun _ => rfl⟩
  have w939158 : ∀ i, s i ∈ I := by
    intro i
    rw [hs i, ← htF]
    exact Submodule.subset_span (Finset.mem_coe.mpr (w754916 _))
  have w990265 : (fun i : Fin (Fintype.card w775883) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i)))
      = fun i : Fin (Fintype.card w775883) =>
        (((Fintype.equivFin w775883).symm i : w775883) :
          IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) := by
    funext i
    rw [hs i, w764904]
    exact w726520 _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card w775883) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    rw [w990265]
    exact w332115.comp _ (Fintype.equivFin w775883).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card w775883) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) = w775883 := by
    rw [w990265]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin w775883).symm i).2
    · intro w573381
      exact ⟨(Fintype.equivFin w775883) ⟨v, w573381⟩, by simp⟩
  have hxJ : ∀ i, algebraMap S A (s i) ∈ Ideal.map (algebraMap S A) I := fun i =>
    Ideal.mem_map_of_mem _ (w939158 i)
  have hgen : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A a) '' (↑(w001921.image (algebraMap S A)) : Set A)) := by
    intro y hy
    rw [← w298841] at hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
    rw [← hf, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ham : a ∈ IsLocalRing.maximalIdeal A := by
      refine w754074 ?_
      rw [← w298841]
      exact Submodule.subset_span (Finset.mem_coe.mpr ha)
    have heq : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (f a • a)
        = IsLocalRing.residue A (f a) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
      rw [smul_eq_mul, mul_comm,
        KaehlerDifferential.w118734]
      exact ham
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, Finset.mem_coe.mpr ha, rfl⟩)
  have w101351 : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin (Fintype.card w775883) =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    intro y hy
    rw [hrange, w847326]
    exact hgen y hy
  have w630314 : Ideal.map (algebraMap S A) I
      = Ideal.span (Set.range fun i : Fin (Fintype.card w775883) => algebraMap S A (s i)) :=
    w720228 k A (v928173 k ι A) (Ideal.map (algebraMap S A) I)
      (IsNoetherian.noetherian _) w754074
      (Fintype.card w775883) (fun i => algebraMap S A (s i)) hxJ w101351
  obtain ⟨w831193, w051119⟩ : ∃ w831193 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, w831193 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (v928173 k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (v928173 k ι A),
      fun i => by simp⟩
  obtain ⟨w425053, B, w222776, w816854⟩ := w987501 w831193 (Fintype.card w775883)
    (fun i : Fin (Fintype.card w775883) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) hind
  have w568529 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin (Fintype.card w775883) ⊕ {j : ι // j ∈ w425053}) :=
    Module.finrank_eq_card_basis B
  have w132578 : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis w831193
  have w657840 : Fintype.card {j : ι // j ∈ w425053} + Fintype.card {j : ι // ¬ (j ∈ w425053)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ w425053))
  rw [Fintype.card_sum, Fintype.card_fin] at w568529
  have w212273 : Fintype.card {j : ι // ¬ (j ∈ w425053)} = Fintype.card w775883 := by omega
  have e : {j : ι // ¬ (j ∈ w425053)} ≃ Fin (Fintype.card w775883) := Fintype.equivFinOfCardEq w212273
  obtain ⟨τ, w642605, w709234⟩ : ∃ τ : Fin (Fintype.card w775883) ⊕ {j : ι // j ∈ w425053} ≃ ι,
      (∀ l : Fin (Fintype.card w775883), τ (Sum.inl l) = ((e.symm l : ι))) ∧
      (∀ j : {j : ι // j ∈ w425053}, τ (Sum.inr j) = (j : ι)) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl {j : ι // j ∈ w425053})).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun j : ι => j ∈ w425053))),
      fun l => rfl, fun j => rfl⟩
  obtain ⟨w, w976717, hwn⟩ : ∃ w : ι → S, (∀ j, j ∈ w425053 → w j = v724479 k ι S j) ∧
      (∀ x : {j : ι // ¬ (j ∈ w425053)}, w (x : ι) = s (e x)) := by
    refine ⟨fun j => if hj : j ∈ w425053 then v724479 k ι S j else s (e ⟨j, hj⟩),
      fun j hj => ?_, fun x => ?_⟩
    · exact dif_pos hj
    · exact dif_neg x.2
  have w489823 : ∀ x : Fin (Fintype.card w775883) ⊕ {j : ι // j ∈ w425053},
      B x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (w (τ x))) := by
    rintro (l | j)
    · rw [w222776 l, w642605 l, hwn (e.symm l), Equiv.apply_symm_apply]
    · rw [w816854 j, w709234 j, w976717 (j : ι) j.2, w051119 (j : ι), w554027,
        w489755]
  have w247230 : ∀ i : ι, (B.reindex τ) i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (w i)) := by
    intro i
    rw [Module.Basis.reindex_apply, w489823 (τ.symm i), Equiv.apply_symm_apply]
  have w241315 := w262333 (v928173 k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) w247230
  have w152692 : algebraMap S A ((v928173 k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (v928173 k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    w257632 k ι S A w
  have w003952 : ((v928173 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) ∉ q := by
    intro hgq
    apply w241315
    rw [← w152692, IsLocalRing.residue_eq_zero_iff, ← w010322]
    exact Ideal.mem_map_of_mem _ hgq
  have w337704 : Ideal.map (algebraMap S A) (Ideal.span (w '' (↑(w425053ᶜ) : Set ι)))
      = Ideal.map (algebraMap S A) I := by
    rw [Ideal.map_span, w630314]
    congr 1
    ext v
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : ¬ (j ∈ w425053) := Finset.mem_compl.mp (Finset.mem_coe.mp hj)
      have w192477 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
      exact ⟨e ⟨j, hj'⟩, by rw [w192477]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨w ((e.symm i : ι)), ⟨(e.symm i : ι), ?_, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (e.symm i).2)
      · have w192477 : w ((e.symm i : ι)) = s (e (e.symm i)) := hwn (e.symm i)
        rw [w192477, Equiv.apply_symm_apply]
  obtain ⟨g₁, w227056, w614460⟩ := w208085 q A
    (Ideal.span (w '' (↑(w425053ᶜ) : Set ι))) I
    (Submodule.fg_span (Set.Finite.image w (Finset.finite_toSet _)))
    (IsNoetherian.noetherian I) w337704
  refine ⟨g₁ * ((v928173 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)), w,
    w425053ᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› hmem with h1 | h2
    · exact w227056 h1
    · exact w003952 h2
  · intro j hj
    have hj' : ¬ (j ∈ w425053) := Finset.mem_compl.mp hj
    have w192477 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
    rw [w192477]
    exact w939158 _
  · exact w635300 g₁
      ((v928173 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) _ _ w614460
  · intro j hj
    have hj' : j ∈ w425053 := by
      by_contra hc
      exact hj (Finset.mem_compl.mpr hc)
    exact ⟨j, w976717 j hj'⟩
  · have hu : IsUnit (algebraMap S
        (Localization.Away (g₁ *
          ((v928173 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))))
        (g₁ * ((v928173 k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :=
      IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

theorem w693646
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = v724479 k ι S i) ∧
      @Algebra.FormallyEtale (MvPolynomial ι k) (Localization.Away g) _ _
        (RingHom.toAlgebra
          (MvPolynomial.eval₂Hom
            ((algebraMap S (Localization.Away g)).comp (algebraMap k S))
            (fun j : ι => algebraMap S (Localization.Away g) (w j)))) := by
  classical
  obtain ⟨g, w, T, hgq, hwI, w428092, w721131, w557112⟩ :=
    w900541 k ι S I q A hIq
  exact ⟨g, w, T, hgq, hwI, w428092, w721131,
    w793653 k ι S g (Localization.Away g) w w557112⟩

end NormalForm

end w165449
end w947660
