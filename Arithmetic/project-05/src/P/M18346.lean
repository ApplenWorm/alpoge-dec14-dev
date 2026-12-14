module
public import P.M11172
public import P.M19170
public import P.M69208
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w367575
open MvPolynomial w439130.V.w618655

private theorem w785329 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have w512847 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (w512847.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem w446235 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : w854558 g y a) : w854558 g (y ∘ e) a := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => w152520 ?_, w954584.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem v458856 {G G' : ℕ → ℕ} (hG : w767388 G) (w932139 : w301977 G G') {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : v178736 ρ) {ω : w473788 ρ} (hD : w605312 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.v079265 o ξ) :
    ∃ (m : ℕ) (T : Finset (Fin (r + 1))), g ≤ m ∧ G^[50] m ≤ G' g ∧
      IsTranscendenceBasis ℚ (fun t : T => ξ t) ∧ ∀ l, w854558 m (fun t : T => ξ t) (ξ l) := by
  classical
  have w840286 : r + 1 ≤ g := hD.2.2.2.1
  have w691115 : ∀ i, v686540 g θ (ρ i) := hD.2.2.2.2.2.2.1
  obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.2.1
  have w759487 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  let y : Option (Fin (r + 1)) → K := fun i => i.elim (algebraMap k K θ) ξ
  let x : Option (Fin (r + 1)) → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (y i)
  obtain ⟨m, Ω, _, _, _, W, T, hgm, w763151, hspec, hbasis, hsize, w132038⟩ :=
    w932139 g (Option (Fin (r + 1))) (AlgebraicClosure K) x (by simp; omega)
  letI w238239 : Algebra k Ω := ((algebraMap (AlgebraicClosure K) Ω).comp
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K))).toAlgebra
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le w759487 49 (G m))
  have w839725 : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le w759487 50 m)
  have hxy : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      aeval x h = algebraMap K (AlgebraicClosure K) (aeval y h) :=
    fun h => (comp_aeval_apply (f := y) (algebraMap K (AlgebraicClosure K)).toIntAlgHom h).symm
  have w307406 : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, v992012 (G^[50] m) h → aeval y h = 0 →
      aeval W h = 0 := fun h hh hy =>
    by_contra fun w713276 => w132038 h hh w713276 ((hxy h).trans (by rw [hy, map_zero]))
  have w266882 : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, aeval W h = 0 → aeval y h = 0 := by
    intro h hW
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure K)) h)
      (by rw [aeval_map_algebraMap]; exact hW)
    rw [aeval_map_algebraMap, hxy] at h1
    exact (algebraMap K (AlgebraicClosure K)).injective (h1.trans (map_zero _).symm)
  have w277923 : W none = algebraMap k Ω θ := by
    have w296000 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := w307406 (rename (fun _ => none) μ) ((w611074.rename _).mono w839725) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
        rw [w741145, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := w785329 (E := AlgebraicClosure K) hμ0 w296000
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    rfl
  let w005195 : Fin (r + 1) → Ω := fun l => W (some l)
  have w692249 : ∀ p : MvPolynomial (Fin (r + 1)) k, v686540 g θ p → aeval ξ p = 0 → aeval w005195 p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hy0 : aeval y q = 0 := by
      rw [w607049.w294349 θ q y rfl, hqp]
      exact hp
    have h := w307406 q (hq.mono w839725) hy0
    rwa [w607049.w294349 θ q W w277923, hqp] at h
  have w068797 : w005195 o = 1 := by
    have h := w307406 (X (some o) - 1) (((w721313 _).v121055 (w002415 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.1.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have w346143 : ∀ i, aeval w005195 (ρ i) = 0 := fun i => w692249 _ (w691115 i) (hξ.1.2.2 i)
  have hrel : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval w005195 p = 0 := by
    intro p hp
    have h := w493976.w205920 ω hρ hξ w005195 w346143 (by rw [w068797]; exact one_ne_zero) p hp
    have he : (fun l => w005195 l / w005195 o) = w005195 := by
      funext l
      rw [w068797, div_one]
    rwa [he] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic (AlgebraicClosure K) (W none)
    rw [w277923]
    exact isAlgebraic_algebraMap (algebraMap K (AlgebraicClosure K) (algebraMap k K θ))
  let T₀ : Finset (Fin (r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have w469732 : ∀ p : MvPolynomial T₀ k, aeval (fun t : T₀ => w005195 t) p = 0 → p = 0 := by
    intro p hp
    have hE : AlgebraicIndependent (AlgebraicClosure K) fun t : T₀ => w005195 t := hbasis.1.comp e e.injective
    have h0 := algebraicIndependent_iff.1 hE
      (MvPolynomial.map ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K)) p) (by
        rw [aeval_def, eval₂_map]
        exact hp)
    exact MvPolynomial.map_injective _ (RingHom.injective _) (h0.trans (map_zero _).symm)
  have w267404 : AlgebraicIndependent k fun t : T₀ => ξ t := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply w469732 p
    have h := hrel (rename (fun t : T₀ => t.1) p) (by rw [aeval_rename]; exact hp)
    rwa [aeval_rename] at h
  have w775872 : AlgebraicIndependent ℚ fun t : T₀ => ξ t :=
    w267404.restrictScalars (algebraMap ℚ k).injective
  have w240261 : ∀ l, w854558 m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    obtain ⟨H, w152520, w954584, hH⟩ := w446235 e (hsize (some l))
    refine ⟨H, w152520, w954584, ?_⟩
    let f : Option T₀ → Option (Fin (r + 1)) := fun o => o.elim (some l) fun t => some t.1
    have h := w266882 (rename f H) (by
      rw [aeval_rename]
      refine (congrArg (fun v => aeval v H) ?_).trans hH
      funext o
      cases o <;> rfl)
    rw [aeval_rename] at h
    refine (congrArg (fun v => aeval v H) ?_).trans h
    funext o
    cases o <;> rfl
  have w598035 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (ξ l) := by
    intro l
    have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option T₀ => o.elim (ξ l) fun t : T₀ => ξ t) := by
      intro hi
      obtain ⟨H, w152520, -, hH⟩ := w240261 l
      exact w152520 ((hi.restrictScalars (algebraMap ℤ ℚ).injective_int) (hH.trans (map_zero _).symm))
    rw [w775872.option_iff_transcendental] at hnot
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hc
    exact hnot hc
  have w621079 : ∀ c : k,
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (algebraMap k K c) := by
    intro c
    have hc : IsAlgebraic ℚ (algebraMap k K c) := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap
    exact IsAlgebraic.tower_top _ hc
  have w264725 : ∀ z : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) z := by
    let L : IntermediateField k K :=
      (algebraicClosure (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) K).toSubfield.toIntermediateField
        fun c => mem_algebraicClosure_iff.2 (w621079 c)
    have hle : IntermediateField.adjoin k (Set.range ξ) ≤ L :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (w598035 l))
    intro z
    have hz : z ∈ L := hle (by rw [hξ.2.1]; exact IntermediateField.mem_top)
    exact mem_algebraicClosure_iff.1 hz
  have w717695 : IsTranscendenceBasis ℚ fun t : T₀ => ξ t := by
    rw [w775872.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨w264725⟩
  exact ⟨m, T₀, hgm, w763151, w717695, w240261⟩

end w367575
end w387988.w430892
