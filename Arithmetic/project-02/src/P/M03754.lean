module
public import P.M48503
public import P.M48423
public import P.M69208
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w403482

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

private theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w321208 {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.v294081 L}
    {x : Fin (r + 1) → L} (h : P.v753664 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := w473788.v294081.v753664.w317189 h (w473788.v294081.w627354 P)
  rw [hx, w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem w785329 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) :
    ∃ e, algebraMap E Ω e = c := by
  have w512847 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (w512847.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

theorem w446235 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : w854558 g y a) : w854558 g (y ∘ e) a := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => w152520 ?_, w954584.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end w403482

theorem w213527 : w821171 := by
  classical
  intro hC G G' hG w932139 S g θ hS K _ _ o ζ hgen
  obtain ⟨_, hD, -⟩ := hS
  have w840286 : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.2.1
  have w759487 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  obtain ⟨K₀, _, _, _, _, Z, ⟨w737203, ξ, hξ, w654995, -⟩, w336062⟩ := S.w976134 hC hgen
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.k K₀).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let x : Option (Fin (S.r + 1)) → K₀ := fun i => i.elim (algebraMap S.k K₀ θ) ξ
  obtain ⟨m, Ω, _, _, _, W, T, hgm, w763151, hspec, hbasis, hsize, w132038⟩ :=
    w932139 g (Option (Fin (S.r + 1))) K₀ x (by simp; omega)
  letI : Algebra S.E Ω := ((algebraMap K₀ Ω).comp (algebraMap S.E K₀)).toAlgebra
  letI : Algebra S.k Ω := ((algebraMap K₀ Ω).comp (algebraMap S.k K₀)).toAlgebra
  haveI : IsScalarTower S.E K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K₀ Ω (algebraMap S.k K₀ c) = algebraMap K₀ Ω (algebraMap S.E K₀ (algebraMap S.k S.E c))
    exact congrArg (algebraMap K₀ Ω) (IsScalarTower.algebraMap_apply S.k S.E K₀ c)
  have w748957 : m ≤ G' g := (Function.id_le_iterate_of_id_le w759487 50 m).trans w763151
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le w759487 49 (G m))
  have w307406 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, v992012 (G^[50] m) h → aeval x h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun w713276 => w132038 h hh w713276 hx
  have w839725 : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le w759487 50 m)
  have w277923 : W none = algebraMap K₀ Ω (algebraMap S.k K₀ θ) := by
    have w296000 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := w307406 (rename (fun _ => none) μ) ((w611074.rename _).mono w839725) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k K₀).toIntAlgHom μ
        rw [w741145, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := w403482.w785329 (E := S.E) hμ0 w296000
    have hx0 := hspec (X none - C (algebraMap S.E K₀ e)) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he]
    exact congrArg (algebraMap K₀ Ω) hx0.symm
  let ζ' : Fin (S.r + 1) → Ω := fun l => W (some l)
  have w694965 : ∀ i, aeval ζ' (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, w840748⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [w607049.w294349 θ q x rfl, w840748]
      exact hξ.2.2 i
    have h := w307406 q (hq.mono w839725) hx0
    rwa [w607049.w294349 θ q W w277923, w840748] at h
  have w301403 : ζ' w737203 = 1 := by
    have h := w307406 (X (some w737203) - 1) (((w721313 _).v121055 (w002415 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  obtain ⟨Z', hZ'⟩ :=
    w473788.v294081.w345183 S.homogeneous w694965 ⟨w737203, hξ.1, by rw [w301403]; exact one_ne_zero⟩
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic K₀ (W none)
    rw [w277923]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hind : AlgebraicIndependent S.E fun t : T₀ => ζ' t :=
    (hbasis.1.comp e e.injective).restrictScalars (algebraMap S.E K₀).injective
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, Z', w737203, ζ', T₀,
    ⟨⟨hξ.1, w301403, w694965⟩, hZ', hind, fun l => ?_⟩, ?_⟩
  · exact (w403482.w446235 e (hsize (some l))).mono w748957
  ·
    refine Set.eq_univ_of_forall fun p => ?_
    intro q d hq h0
    have h1 : aeval ζ' q = 0 := (w403482.w321208 hZ' hq).1 h0
    have h2 : aeval ξ q = 0 := by
      have h := hspec (rename some (map (algebraMap S.E K₀) q)) (by
        rw [aeval_rename, aeval_map_algebraMap]
        exact h1)
      rwa [aeval_rename, aeval_map_algebraMap] at h
    have hp : p ∈ S.w213036 Z := by rw [w336062]; trivial
    exact hp q d hq ((w403482.w321208 w654995 hq).2 h2)

end w387988.w430892
