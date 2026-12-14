import P.M32390

namespace w439130.w772194.w554757

open MvPolynomial TensorProduct

theorem w945910 {R Q F : Type} [CommRing R] [AddCommGroup Q]
    [Module R Q] [Module.Finite R Q] [Field F] [Algebra R F] (hQ : Subsingleton (F ⊗[R] Q)) :
    ∃ s : R, algebraMap R F s ≠ 0 ∧ ∀ m : Q, s • m = 0 := by
  let p : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R F), RingHom.ker_isPrime _⟩
  have hp : p ∉ Module.support R Q := by
    intro hmem
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hmem
    have : p.asIdeal.IsPrime := p.isPrime
    have hunit : p.asIdeal.primeCompl ≤ (IsUnit.submonoid F).comap (algebraMap R F) :=
      fun x hx => isUnit_iff_ne_zero.mpr fun h => hx (RingHom.mem_ker.mpr h)
    let ψ := Ideal.ResidueField.lift p.asIdeal (algebraMap R F) le_rfl hunit
    let _ : Algebra p.asIdeal.ResidueField F := ψ.toAlgebra
    have : IsScalarTower R p.asIdeal.ResidueField F := IsScalarTower.of_algebraMap_eq
      fun r => (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap R F) le_rfl hunit r).symm
    have h1 : Nontrivial (F ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[R] Q)) :=
      Module.FaithfullyFlat.lTensor_nontrivial _ _ _
    exact not_nontrivial_iff_subsingleton.mpr hQ
      (AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField F F Q).symm.toEquiv.nontrivial
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hp
  obtain ⟨s, hs, w217862⟩ := hp
  exact ⟨s, fun h => w217862 (RingHom.mem_ker.mpr h), fun m => Module.mem_annihilator.mp hs m⟩

theorem w446673 {P F : Type} [CommRing P] [IsNoetherianRing P]
    [Field F] [Algebra P F] {n ι κ : Type} [Fintype n] (I : Ideal P)
    (hI : ∀ a ∈ I, algebraMap P F a = 0) (d : n → P) (w084702 : ∀ i, d i ∈ I) (D : n → P → P)
    (hd : ∀ x ∈ I, x - ∑ i, D i x * d i ∈ I ^ 2) (g : ι → P) (hg : Ideal.span (Set.range g) = I)
    (μ : κ → ι) (hμ : ∀ j, (fun i => algebraMap P F (D i (g j))) ∈
      Submodule.span F (Set.range fun a => fun i => algebraMap P F (D i (g (μ a))))) :
    ∃ h, algebraMap P F h ≠ 0 ∧ ∀ j, h * g j ∈ Ideal.span (Set.range (g ∘ μ)) := by
  have w249795 : ∀ j, g j ∈ I := fun j => hg ▸ Ideal.subset_span ⟨j, rfl⟩
  let K : Submodule P I := Submodule.comap I.subtype (Ideal.span (Set.range (g ∘ μ)))
  let T : I →ₗ[P] F ⊗[P] (I ⧸ K) := TensorProduct.mk P F (I ⧸ K) 1 ∘ₗ K.mkQ
  have hTK : ∀ y ∈ K, T y = 0 := fun y hy => by
    simp only [T, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero K).mpr hy, map_zero]
  have hsq : ∀ r (hr : r ∈ I), r ∈ I ^ 2 → T ⟨r, hr⟩ = 0 := by
    intro r hr w367731
    have hle : I ^ 2 ≤ Submodule.map I.subtype (LinearMap.ker T) := by
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      refine ⟨a • ⟨b, hb⟩, ?_, rfl⟩
      change T (a • ⟨b, hb⟩) = 0
      rw [map_smul, ← algebraMap_smul F a (T _), hI a ha, zero_smul]
    obtain ⟨y, hy, hyr⟩ := hle w367731
    obtain rfl : y = ⟨r, hr⟩ := Subtype.ext hyr
    exact hy
  let L : (n → F) →ₗ[F] F ⊗[P] (I ⧸ K) := Fintype.linearCombination F fun i => T ⟨d i, w084702 i⟩
  have hL : ∀ x (hx : x ∈ I), T ⟨x, hx⟩ = L fun i => algebraMap P F (D i x) := by
    intro x hx
    have hsum : ∑ i, D i x * d i ∈ I := sum_mem fun i _ => Ideal.mul_mem_left _ _ (w084702 i)
    have hsplit : (⟨x, hx⟩ : I) = ⟨_, sub_mem hx hsum⟩ + ∑ i, D i x • ⟨d i, w084702 i⟩ :=
      Subtype.ext (by simp)
    rw [hsplit, map_add, hsq _ _ (hd x hx), zero_add, map_sum, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, algebraMap_smul]
  have w137398 : ∀ j, T ⟨g j, w249795 j⟩ = 0 := by
    intro j
    have w477261 : Submodule.span F
        (L '' Set.range fun a => fun i => algebraMap P F (D i (g (μ a)))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [← hL _ (w249795 (μ a))]
      exact hTK _ (Ideal.subset_span ⟨a, rfl⟩)
    have h1 := Submodule.mem_map_of_mem (f := L) (hμ j)
    rw [Submodule.map_span, w477261, Submodule.mem_bot] at h1
    rw [hL (g j) (w249795 j), h1]
  have hT : ∀ y, T y = 0 := by
    intro y
    have hle : Ideal.span (Set.range g) ≤ Submodule.map I.subtype (LinearMap.ker T) :=
      Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨⟨g j, w249795 j⟩, w137398 j, rfl⟩)
    obtain ⟨y', hy', w315725⟩ := hle (by rw [hg]; exact y.2)
    obtain rfl : y' = y := Subtype.ext w315725
    exact hy'
  have hsub : Subsingleton (F ⊗[P] (I ⧸ K)) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    induction z with
    | tmul f m =>
      obtain ⟨y, rfl⟩ := K.mkQ_surjective m
      have h1 : f ⊗ₜ[P] K.mkQ y = f • T y := by
        change _ = f • (1 : F) ⊗ₜ[P] K.mkQ y
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h1, hT, smul_zero]
    | add z w hz hw => rw [hz, hw, add_zero]
  obtain ⟨s, hs0, hs⟩ := w945910 hsub
  refine ⟨s, hs0, fun j => ?_⟩
  have h := hs (Submodule.Quotient.mk ⟨g j, w249795 j⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  simpa [K] using h

variable {k : Type} [Field k] {N : ℕ}

theorem w789898 {S : Type} [CommRing S] [Algebra k S]
    [Algebra.FormallySmooth k S] (π : MvPolynomial (Fin N) k →ₐ[k] S)
    (hπ : Function.Surjective π) :
    ∃ d : Fin N → MvPolynomial (Fin N) k, (∀ i, d i ∈ RingHom.ker π) ∧
      ∀ x ∈ RingHom.ker π, x - ∑ i, pderiv i x * d i ∈ RingHom.ker π ^ 2 := by
  obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_surjection π hπ).mp inferInstance
  let mk := Ideal.Quotient.mkₐ k (RingHom.ker π.toRingHom ^ 2)
  have w114966 : ∀ s, π.kerSquareLift (σ s) = s := fun s => congr($hσ s)
  have w062960 : ∀ x, π.kerSquareLift (mk x) = π x := fun x => π.kerSquareLift_mk x
  have w441061 : ∀ u v, π.kerSquareLift u = 0 → π.kerSquareLift v = 0 → u * v = 0 := by
    intro u v hu w573381
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ v
    rw [w062960] at hu w573381
    rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul hu w573381
  choose y hy using fun i => Ideal.Quotient.mkₐ_surjective k _ (σ (π (X i)))
  have hd : ∀ i, mk (X i - y i) = mk (X i) - σ (π (X i)) := fun i => by rw [map_sub, hy]
  have key : ∀ f, mk f - σ (π f) = ∑ i, mk (pderiv i f) * mk (X i - y i) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, MvPolynomial.algHom_C,
        AlgHom.commutes, sub_self]
    | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, ← hp, ← hq]; ring
    | mul_X p n hp =>
      have hz : (mk p - σ (π p)) * (mk (X n) - σ (π (X n))) = 0 :=
        w441061 _ _ (by rw [map_sub, w062960, w114966, sub_self]) (by rw [map_sub, w062960, w114966, sub_self])
      have hsum : ∑ i, mk (pderiv i (p * X n)) * mk (X i - y i) =
          (∑ i, mk (pderiv i p) * mk (X i - y i)) * mk (X n) + mk p * mk (X n - y n) := by
        simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, map_add, map_mul, add_mul, Finset.sum_add_distrib, apply_ite mk, map_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, ← hp, hd, map_mul, map_mul, map_mul]
      linear_combination -hz
  refine ⟨fun i => X i - y i, fun i => ?_, fun x hx => ?_⟩
  · rw [RingHom.mem_ker, map_sub, ← w062960 (y i), hy, w114966, sub_self]
  · have h := key x
    rw [RingHom.mem_ker.mp hx, map_zero, sub_zero] at h
    have : mk (x - ∑ i, pderiv i x * (X i - y i)) = 0 := by
      rw [map_sub, map_sum, h]
      simp only [map_mul, sub_self]
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this

theorem w437360 {S F : Type} [CommRing S] [Algebra k S]
    [Algebra.FormallySmooth k S] [Field F] [Algebra k F] [Algebra S F] [IsScalarTower k S F]
    (π : MvPolynomial (Fin N) k →ₐ[k] S) (hπ : Function.Surjective π) {ι : Type}
    (g : ι → MvPolynomial (Fin N) k) (hg : Ideal.span (Set.range g) = RingHom.ker π) {κ : Type}
    (μ : κ → ι) (hμ : ∀ j, w815964 ((IsScalarTower.toAlgHom k S F).comp π) (g j) ∈
      Submodule.span F
        (Set.range fun a => w815964 ((IsScalarTower.toAlgHom k S F).comp π) (g (μ a)))) :
    ∃ h, IsScalarTower.toAlgHom k S F (π h) ≠ 0 ∧
      ∀ j, h * g j ∈ Ideal.span (Set.range (g ∘ μ)) := by
  let _ : Algebra (MvPolynomial (Fin N) k) F :=
    ((IsScalarTower.toAlgHom k S F).comp π).toRingHom.toAlgebra
  obtain ⟨d, w084702, hd⟩ := w789898 π hπ
  refine w446673 (RingHom.ker π) (fun a ha => ?_) d w084702
    (fun i => pderiv i) hd g hg μ hμ
  change IsScalarTower.toAlgHom k S F (π a) = 0
  rw [RingHom.mem_ker.mp ha, map_zero]

end w439130.w772194.w554757
