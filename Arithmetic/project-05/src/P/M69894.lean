module
public import P.M48503
public import P.M60378
public import P.M69208
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892.w842550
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

theorem w438013 {G G' : ℕ → ℕ} (hG : w767388 G) (w932139 : w301977 G G') (S : w192698) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (w619246 : ∀ i, v686540 g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.w402805 o x) (w689345 : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.w402805 o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, w854558 m (fun t : T => ξ t) (ξ l)) ∧
      w309589 S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, v992012 (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have w094727 : ∀ i, v686540 g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have w840286 : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.2.1
  have w759487 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let w351761 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, w479179, W, T, hgm, w763151, hspec, hbasis, hsize, w132038⟩ :=
    w932139 g₀ (Option (Fin (S.r + 1))) S.E w351761 (by simp; omega)
  letI w238239 : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le w759487 49 (G m))
  have w307406 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, v992012 (G^[50] m) h → aeval w351761 h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun w713276 => w132038 h hh w713276 hx
  have w839725 : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le w759487 50 m)
  have w277923 : W none = algebraMap S.k Ω θ := by
    have w296000 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := w307406 (rename (fun _ => none) μ) ((w611074.rename _).mono w839725) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [w741145, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := w785329 (E := S.E) hμ0 w296000
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have w608196 : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact w277923.symm
    · rfl
  have w692249 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, v686540 g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval w351761 q = 0 := by
      rw [w607049.w294349 θ q w351761 rfl, hqp]
      exact hp
    have h := w307406 q (hq.mono w839725) hx0
    rwa [w607049.w294349 θ q W w277923, hqp] at h
  have w938824 : ξ o = 1 := by
    have h := w307406 (X (some o) - 1) (((w721313 _).v121055 (w002415 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [w277923, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have w392895 : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have w003287 : S.ω.w402805 o ξ := ⟨hx.1, w938824, fun i => w692249 _ (w094727 i) (hx.2.2 i)⟩
  have w786965 : ∀ i, aeval ξ (σ i) = 0 := fun i => w692249 _ (w619246 i) (w689345 i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have w240261 : ∀ l, w854558 m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact w446235 e (hsize (some l))
  have w217862 : w309589 S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have w407052 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, v992012 (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval w351761 h ≠ 0 := by
    intro h hb w713276
    rw [w608196] at w713276
    exact w132038 h hb w713276
  exact ⟨m, Ω, instF, instC, w238239, w479179, instT, ξ, T₀, hgm, w763151, w003287, w786965, w392895, w240261, w217862, w407052⟩

end w387988.w430892.w842550
