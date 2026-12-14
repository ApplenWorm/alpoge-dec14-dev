import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w955548
open Polynomial IntermediateField

theorem w011405 {k : Type} [Field k] [IsAlgClosed k] (f : k[X]) (hf : Squarefree f)
    (hd : 0 < f.natDegree) : ∀ b : RatFunc k, b ^ 2 ≠ algebraMap k[X] (RatFunc k) f := by
  intro b hb
  have w029106 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree w029106]; exact_mod_cast hd.ne')
  have h1 : rootMultiplicity a f = 1 := by
    have hpos : 0 < rootMultiplicity a f := (rootMultiplicity_pos w029106).2 ha
    have hle : rootMultiplicity a f ≤ 1 := by
      by_contra h
      have h2 : (X - C a) ^ 2 ∣ f := (le_rootMultiplicity_iff w029106).1 (by omega)
      exact not_isUnit_X_sub_C a (hf (X - C a) (by rwa [← pow_two]))
    omega
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := IsFractionRing.injective _ _
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hq' : algebraMap k[X] (RatFunc k) b.denom ≠ 0 := by
    intro h; exact hq (hinj (by rw [h, map_zero]))
  have key : b.num ^ 2 = f * b.denom ^ 2 := by
    apply hinj
    rw [← b.num_div_denom, div_pow, div_eq_iff (pow_ne_zero 2 hq')] at hb
    simp only [map_pow, map_mul]
    exact hb
  have hp : b.num ≠ 0 := by
    intro h0
    rw [h0] at key
    have : f * b.denom ^ 2 = 0 := by rw [← key]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact w029106 h
    · exact hq (pow_eq_zero_iff two_ne_zero |>.1 h)
  have e1 : rootMultiplicity a (b.num ^ 2) = 2 * rootMultiplicity a b.num := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  have e2 : rootMultiplicity a (f * b.denom ^ 2) = 1 + 2 * rootMultiplicity a b.denom := by
    rw [rootMultiplicity_mul (mul_ne_zero w029106 (pow_ne_zero 2 hq)), h1, pow_two,
      rootMultiplicity_mul (mul_ne_zero hq hq)]; ring
  have w694113 := congrArg (rootMultiplicity a) key
  omega

def v185148 {k : Type} [Field k] (f : k[X]) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) f)

section Field
variable {k : Type} [Field k] (f : k[X]) [Fact (Irreducible (v185148 f))]

def v594492 : AdjoinRoot (v185148 f) := algebraMap (RatFunc k) (AdjoinRoot (v185148 f)) RatFunc.X

theorem w944942 (p : k[X]) :
    aeval (v594492 f) p =
      algebraMap (RatFunc k) (AdjoinRoot (v185148 f)) (algebraMap k[X] (RatFunc k) p) := by
  rw [v594492, aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
    aeval_X_left_apply]

theorem v797687 (E : IntermediateField k (AdjoinRoot (v185148 f))) (ht : v594492 f ∈ E) (r : RatFunc k) :
    algebraMap (RatFunc k) (AdjoinRoot (v185148 f)) r ∈ E := by
  have hp : ∀ p : k[X], aeval (v594492 f) p ∈ E := by
    intro p
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (E.algebraMap_mem _) (pow_mem ht i)
  rw [← r.num_div_denom, map_div₀, ← w944942, ← w944942]
  exact div_mem (hp _) (hp _)

theorem w811317 : Module.finrank (RatFunc k) (AdjoinRoot (v185148 f)) = 2 := by
  have h0 : v185148 f ≠ 0 := (Fact.out : Irreducible (v185148 f)).ne_zero
  rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim, v185148, natDegree_X_pow_sub_C]

theorem w798439 :
    Module.finrank k⟮v594492 f⟯ (AdjoinRoot (v185148 f)) = 2 := by
  let φ : RatFunc k →+* k⟮v594492 f⟯ :=
    (algebraMap (RatFunc k) (AdjoinRoot (v185148 f))).codRestrict k⟮v594492 f⟯
      (v797687 f _ (mem_adjoin_simple_self k _))
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap (RatFunc k) (AdjoinRoot (v185148 f))).injective
      (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    let ψ := IsScalarTower.toAlgHom k (RatFunc k) (AdjoinRoot (v185148 f))
    have hle : k⟮v594492 f⟯ ≤ ψ.fieldRange :=
      adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨RatFunc.X, rfl⟩)
    obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle hx)
    exact ⟨r, Subtype.ext hr⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective φ hbij)
    (RingEquiv.refl (AdjoinRoot (v185148 f))) (by ext r; rfl)]
  exact w811317 f

theorem w711162 : k⟮v594492 f, AdjoinRoot.root (v185148 f)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : v594492 f ∈ k⟮v594492 f, AdjoinRoot.root (v185148 f)⟯ := subset_adjoin k _ (by simp)
  have hy : AdjoinRoot.root (v185148 f) ∈ k⟮v594492 f, AdjoinRoot.root (v185148 f)⟯ :=
    subset_adjoin k _ (by simp)
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (v797687 f _ ht _) (pow_mem hy i)

theorem w177932 : AdjoinRoot.root (v185148 f) ^ 2 = aeval (v594492 f) f := by
  have h : eval₂ (AdjoinRoot.of (v185148 f)) (AdjoinRoot.root (v185148 f))
      (X ^ 2 - C (algebraMap k[X] (RatFunc k) f)) = 0 := AdjoinRoot.eval₂_root (v185148 f)
  rw [w944942]
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

end Field

end w955548

theorem w955548 : v748001 := by
  intro k _ _ _ f hf hd
  have hirr : Irreducible (w955548.v185148 f) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (w955548.w011405 f hf hd)
  have : Fact (Irreducible (w955548.v185148 f)) := ⟨hirr⟩
  have w592256 : Transcendental k (w955548.v594492 f) :=
    (transcendental_algebraMap_iff
      (algebraMap (RatFunc k) (AdjoinRoot (w955548.v185148 f))).injective).2
      RatFunc.transcendental_X
  have hfin := w955548.w798439 f
  refine ⟨AdjoinRoot (w955548.v185148 f), inferInstance, inferInstance, w955548.v594492 f,
    AdjoinRoot.root _, ⟨⟨w955548.v594492 f, w592256,
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)⟩, ?_⟩,
    w592256, w955548.w711162 f, w955548.w177932 f, hfin⟩
  intro x hx
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
  exact ⟨c, hc⟩

end w439130.w242815
