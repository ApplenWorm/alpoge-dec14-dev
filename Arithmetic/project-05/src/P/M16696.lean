module
public import P.M79251
public import P.M60378
public import P.M30603
public import P.M97458
public import P.M71876
public import P.M86579
public import P.M39096

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w806713

theorem v713420 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

variable (S : w192698)

theorem w793634 (hC : w366495) (w138681 : w578328) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hgen : S.ω.v079265 o ξ) :
    Nonempty (S.ω.w126505 o ξ) := by
  classical
  obtain ⟨w660186, hadj, w264725⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ξ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ξ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ξ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have w512697 : S.ω.w402805 o fun l => ι (ξ l) :=
    ⟨w660186.1, show ι (ξ o) = 1 by rw [w660186.2.1, map_one], fun i => by rw [v713420, w660186.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.v294081 K₁, P.v753664 fun l => ι (ξ l) :=
    w473788.v294081.w345183 S.homogeneous w512697.2.2 ⟨o, w660186.1, by rw [w512697.2.1]; exact one_ne_zero⟩
  have w608835 : S.v129616 P := by
    refine ⟨o, _, w512697, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.v294081 S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := w473788.v294081.v753664.w317189 hP (w473788.v294081.w627354 P)
    rw [hx, w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), v713420,
      map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact w264725 S.E p q m hq h0
  obtain ⟨H, hH, w900837⟩ := w389023 S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.w213036 P, S.v089970 τ p ∈ S.w213036 P := by
    rw [hH]
    exact w900837
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => w019208 S hstab ι w660186 hadj hP hc
  have w678242 : S.w788159 P P := by
    refine w138681 S K₁ K₁ P P w608835 fun q e hq h0 => ?_
    refine (S.w223748 P P).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p ?_
    rw [SetLike.mem_coe, S.w594019]
    intro p' hp'
    rw [hH] at hp hp' ⊢
    exact H.add_mem hp' hp
  obtain ⟨n, D, e, he, w107972, w855606⟩ := w429237 S w678242 ι w660186 hadj hP halg
  refine ⟨⟨w660186, hadj, n, D, e, he, w107972, ?_⟩⟩
  intro b hb i l
  by_cases w529691 : ξ b = 0
  · rw [w529691, div_zero, map_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨D', hD'⟩ := w855606 i
  have w863052 : S.w911943 D' P = fun a => algebraMap S.E K₁ (algebraMap S.k S.E (e i a)) := by
    funext a
    have h1 := congrArg ι (w107972 i a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S.k S.E K₁] at h1
    rw [← h1]
    change S.G.v489398 S.homogeneous a (D'.restrictScalars S.k) P = _
    rw [w473788.w606158.w326862 S.G S.homogeneous a _ hP w512697]
    simp only [w473788.v080867, map_sum, map_mul, v713420, Derivation.coe_restrictScalars, hD']
  have w451495 : ι (ξ b) ≠ 0 := (map_ne_zero ι).2 w529691
  have hreg := w757848 S w608835 H hH D' _ w863052 hP hb w451495 l
  simp only [← map_div₀, hD'] at hreg
  exact w339132 ι halg (fun j => ξ j / ξ b) hreg

end w806713

theorem w779510 : w806713 := by
  intro hC w138681 k _ _ r ι ρ hρ ω G w217862 w005232 K _ _ o ξ hgen
  exact w806713.w793634
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := w217862, closed := w005232,
      E := AlgebraicClosure k } hC w138681 hgen

end w387988.w430892
