import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w035319

open MvPolynomial
open Classical

def v957874 (ι : Type) [Fintype ι] : (ι → ℂ) →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (X i)

lemma w830658 {ι : Type} [Fintype ι] (w : ι → ℂ) : v957874 ι w = ∑ i, w i • X i := by
  simp [v957874]

def v489398 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f fun j => if i = j then 1 else 0) * X i

lemma w004672 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) :
    eval w (v489398 f) = f w := by
  rw [LinearMap.pi_apply_eq_sum_univ f w]
  simp [v489398, mul_comm]

lemma w545047 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    (v489398 f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

lemma w152410 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (hf : f ≠ 0) : v489398 f ≠ 0 := by
  intro h
  apply hf
  refine LinearMap.ext fun w => ?_
  simpa [h] using (w004672 f w).symm

lemma v044035 {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M) (hk : ∀ q, (∀ i, φ (X i) q = 0) → q = 0)
    (s : Finset M) :
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, eval w P ≠ 0 →
      ∀ q ∈ Submodule.span ℂ (s : Set M), φ (v957874 ι w) q = 0 → q = 0 := by
  let R := MvPolynomial ι ℂ
  let _ : Module R M := Module.compHom M φ.toRingHom
  have w387345 : ∀ (r : R) (m : M), r • m = φ r m := fun _ _ => rfl
  have : IsScalarTower ℂ R M := ⟨fun c r m => by simp [w387345, map_smul]⟩
  let N := Submodule.span R (s : Set M)
  have hfin := associatedPrimes.finite R N
  let V : Ideal R → Submodule ℂ (ι → ℂ) := fun p => (p.restrictScalars ℂ).comap (v957874 ι)
  have hex : ∀ p : Ideal R, ∃ f : (ι → ℂ) →ₗ[ℂ] ℂ, V p < ⊤ → f ≠ 0 ∧ V p ≤ LinearMap.ker f := by
    intro p
    by_cases h : V p < ⊤
    · obtain ⟨f, hf, hle⟩ := (V p).exists_le_ker_of_lt_top h
      exact ⟨f, fun _ => ⟨hf, hle⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hex
  have hlt : ∀ p ∈ associatedPrimes R N, V p < ⊤ := by
    intro p hp
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    obtain ⟨hpr, x, rfl⟩ := hp
    rw [lt_top_iff_ne_top]
    intro htop
    apply hpr.ne_top
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    have hx : x = 0 := by
      apply Subtype.ext
      apply hk
      intro i
      have hi : (fun j => if i = j then (1 : ℂ) else 0) ∈ V (Submodule.colon ⊥ {x}) := by
        rw [htop]; trivial
      have hi' : v957874 ι (fun j => if i = j then (1 : ℂ) else 0) = X i := by
        simp [w830658]
      simp only [V, Submodule.mem_comap, Submodule.restrictScalars_mem, hi',
        Submodule.mem_colon_singleton, Submodule.mem_bot] at hi
      exact congrArg Subtype.val hi
    simp [hx]
  refine ⟨∏ p ∈ hfin.toFinset, v489398 (f p), ∑ p ∈ hfin.toFinset, 1, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact w152410 _ (hf p (hlt p hp)).1
  · exact IsHomogeneous.prod _ _ _ fun p _ => w545047 _
  · intro w hw q hq w190203
    by_contra w713276
    have w419551 : q ∈ N := Submodule.span_le_restrictScalars ℂ R (s : Set M) hq
    have hreg : ¬ IsSMulRegular N (v957874 ι w) := by
      intro hr
      apply w713276
      have : (⟨q, w419551⟩ : N) = 0 := by
        apply hr
        apply Subtype.ext
        simp [w387345, w190203]
      exact congrArg Subtype.val this
    have hmem : v957874 ι w ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R N]
      exact hreg
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hwp⟩ := hmem
    apply hw
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨p, hfin.mem_toFinset.2 hp, ?_⟩
    rw [w004672]
    exact (hf p (hlt p hp)).2 (show w ∈ V p from hwp)

end w035319

theorem w035319 : w033045 := by
  intro M ι _ _ _ T A hc hk hA
  classical
  obtain ⟨s, rfl⟩ := hA
  let S : Set (Module.End ℂ M) := Set.range T
  have hS : S.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hc i j
  have := Algebra.isMulCommutative_adjoin ℂ hS
  let _ : CommRing (Algebra.adjoin ℂ S) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ S)) with
      mul_comm := fun a b => this.is_comm.comm a b }
  let ψ : MvPolynomial ι ℂ →ₐ[ℂ] Algebra.adjoin ℂ S :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M := (Algebra.adjoin ℂ S).val.comp ψ
  have w249483 : ∀ i, φ (MvPolynomial.X i) = T i := by
    intro i
    simp [φ, ψ]
  obtain ⟨P, e, hP, w627885, w106157⟩ := w035319.v044035 φ
    (fun q hq => hk q fun i => by simpa [w249483] using hq i) s
  refine ⟨P, e, hP, w627885, fun w hw q hq w190203 => w106157 w hw q hq ?_⟩
  simpa [w035319.w830658, map_sum, map_smul, w249483] using w190203

end w439130.w705092.v028199
