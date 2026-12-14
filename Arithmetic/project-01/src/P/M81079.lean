import Mathlib
set_option autoImplicit false
noncomputable section
namespace w419881.w160956
open MvPolynomial PrimeSpectrum Topology Set TensorProduct
variable {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F]
def v749107 (a : R →+* K) : PrimeSpectrum R := ⟨RingHom.ker a, RingHom.ker_isPrime a⟩
theorem w961085 (a : S →+* K) (ψ : R →+* S) : comap ψ (v749107 a) = v749107 (a.comp ψ) := rfl
def v568754 (T : Finset (Finset R × R)) : Set (PrimeSpectrum R) := {x | ∃ t ∈ T, (∀ p ∈ t.1, p ∈ x.asIdeal) ∧ t.2 ∉ x.asIdeal}
theorem w179061 (p : R) : IsConstructible {x : PrimeSpectrum R | p ∈ x.asIdeal} := by
  convert (isConstructible_basicOpen (f := p)).compl using 1
  ext x; simp
theorem w762408 (T : Finset (Finset R × R)) : IsConstructible (v568754 T) := by
  convert IsConstructible.biUnion T.finite_toSet fun t _ => (IsConstructible.biInter t.1.finite_toSet fun p _ => w179061 p).inter (w179061 t.2).compl using 1
  ext x
  simp only [v568754, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, exists_prop, Finset.mem_coe]
theorem w663145 {s : Set (PrimeSpectrum R)} (h : IsConstructible s) : ∃ T, s = v568754 T := by
  classical
  obtain ⟨D, rfl⟩ := exists_constructibleSetData_iff.2 h
  refine ⟨Finset.image (fun C : BasicConstructibleSetData R => (Finset.univ.image C.g, C.f)) D, Set.ext fun x => ?_⟩
  simp only [v568754, mem_ofPred_eq, Finset.exists_mem_image, Finset.forall_mem_image, ConstructibleSetData.toSet, BasicConstructibleSetData.toSet, mem_iUnion, exists_prop]
  exact exists_congr fun C => and_congr_right fun _ => by simp [range_subset_iff]
theorem w237376 (ψ : R →+* S) {s : Set (PrimeSpectrum R)} (h : IsConstructible s) : IsConstructible (comap ψ ⁻¹' s) := by
  classical
  obtain ⟨T, rfl⟩ := w663145 h
  convert w762408 (T.image fun t => (t.1.image ψ, ψ t.2)) using 1
  ext x
  simp only [v568754, mem_preimage, mem_ofPred_eq, Finset.exists_mem_image, Finset.forall_mem_image]
  rfl
theorem w922972 {σ : Type} [Finite σ] {s : Set (PrimeSpectrum (MvPolynomial σ R))} (h : IsConstructible s) : IsConstructible (comap (C : R →+* MvPolynomial σ R) '' s) :=
  isConstructible_comap_image (RingHom.finitePresentation_algebraMap.2 inferInstance : (algebraMap R (MvPolynomial σ R)).FinitePresentation) h
theorem w682756 (a : R →+* K) (b : R →+* F) (h : RingHom.ker b = RingHom.ker a) : ∃ (Ω : Type) (_ : Field Ω) (i : K →+* Ω) (j : F →+* Ω), i.comp a = j.comp b := by
  let _ := (RingHom.kerLift a).toAlgebra
  let _ := (Ideal.Quotient.lift (RingHom.ker a) b fun _ m => h.ge m).toAlgebra
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (R ⧸ RingHom.ker a) K F (RingHom.kerLift_injective a)
    (RingHom.lift_injective_of_ker_le_ideal _ (fun _ m => h.ge m) h.le)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[R ⧸ RingHom.ker a] F)
  refine ⟨_ ⧸ m, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom, RingHom.ext fun r => congrArg (Ideal.Quotient.mk m) ?_⟩
  exact RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R ⧸ RingHom.ker a) (A := K) (B := F)) (Ideal.Quotient.mk _ r)
theorem v288850 [IsAlgClosed K] {σ : Type} [Finite σ] (a : R →+* K) (q : PrimeSpectrum (MvPolynomial σ R)) (h : comap C q = v749107 a) {f : MvPolynomial σ R} (hf : f ∉ q.asIdeal) :
    ∃ y : σ → K, (∀ g ∈ q.asIdeal, eval₂Hom a y g = 0) ∧ eval₂Hom a y f ≠ 0 := by
  obtain ⟨Ω, _, i, j, e⟩ := w682756 a ((algebraMap _ q.asIdeal.ResidueField).comp C) (by
    rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
    exact congrArg PrimeSpectrum.asIdeal h)
  let w : MvPolynomial σ K →+* Ω := eval₂Hom i fun s => j (algebraMap (MvPolynomial σ R) q.asIdeal.ResidueField (X s))
  have key : w.comp (map a) = j.comp (algebraMap _ q.asIdeal.ResidueField) :=
    ringHom_ext (fun r => by simpa [w] using RingHom.congr_fun e r) fun s => by simp [w]
  have mem : ∀ g, map a g ∈ RingHom.ker w ↔ g ∈ q.asIdeal := fun g => by
    rw [RingHom.mem_ker, show w (map a g) = j (algebraMap _ q.asIdeal.ResidueField g) from RingHom.congr_fun key g, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  have ev : ∀ (y : σ → K) g, aeval y (map a g) = eval₂Hom a y g := fun y g => eval_map a y g
  have n := mt (mem f).1 hf
  rw [← (RingHom.ker_isPrime w).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K), MvPolynomial.mem_vanishingIdeal_iff] at n
  simp only [not_forall] at n
  obtain ⟨y, hy, n⟩ := n
  exact ⟨y, fun g m => (ev y g).symm.trans (hy _ ((mem g).2 m)), fun z => n ((ev y f).trans z)⟩
def ev (e : ℕ → S) : MvPolynomial ℕ ℤ →+* S := (aeval e : MvPolynomial ℕ ℤ →ₐ[ℤ] S)
theorem w695311 (e : ℕ → S) (i : ℕ) : ev e (X i) = e i := aeval_X e i
theorem w608961 (a : R →+* S) (e : ℕ → R) : a.comp (ev e) = ev (a ∘ e) :=
  ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [w695311]
theorem v616128 (T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ)) : ∃ m, ∀ (K : Type) [Field K] (e e' : ℕ → K), (∀ i < m, e i = e' i) → v749107 (ev e) ∈ v568754 T → v749107 (ev e') ∈ v568754 T := by
  have v : ∀ p : MvPolynomial ℕ ℤ, ∀ᶠ m in Filter.atTop, ∀ i ∈ p.vars, i < m := fun p => (Filter.eventually_all_finset _).2 fun i _ => Filter.eventually_gt_atTop i
  obtain ⟨m, hm⟩ := ((Filter.eventually_all_finset T).2 fun t _ => ((Filter.eventually_all_finset t.1).2 fun p _ => v p).and (v t.2)).exists
  refine ⟨m, fun K _ e e' h ⟨t, ht, h1, h2⟩ => ?_⟩
  have c : ∀ p : MvPolynomial ℕ ℤ, (∀ i ∈ p.vars, i < m) → ev e p = ev e' p := fun p hp =>
    hom_congr_vars (Subsingleton.elim _ _) (fun i hi _ => by rw [w695311, w695311, h i (hp i hi)]) rfl
  exact ⟨t, ht, fun p hp => (c p ((hm t ht).1 p hp)).symm.trans (h1 p hp), fun z => h2 ((c _ (hm t ht).2).trans z)⟩
end w419881.w160956
