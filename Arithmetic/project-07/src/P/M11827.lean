module
public import P.M51548

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221

namespace w653097

theorem w592472 {τ K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (hx : w854558 g y x) : IsAlgebraic (gen y) x := by
  obtain ⟨H, hH, -, w579418⟩ := hx
  by_contra hna
  have w592256 : Transcendental (Algebra.adjoin ℚ (Set.range y)) x := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy x).2 w592256
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact w579418)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

theorem w807917 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {F : IntermediateField ℚ A} {E : IntermediateField ℚ B} (h : ∀ y ∈ F, φ y ∈ E) {x : A}
    (hx : IsAlgebraic F x) : IsAlgebraic E (φ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : F →+* E :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hp, ?_⟩
  have hcomp : (algebraMap E B).comp ψ = φ.comp (algebraMap F A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx,
    map_zero]

def w540076 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end w653097

open w653097

theorem w766283 : w653097 := by
  intro trans indep w283887 w947678 X g e τ _ S a K' _ _ _ x' hX hT ha heq hind htop hU w264725
  have hY : AlgebraicIndependent ℚ (w263211 X S x') := indep X g τ S a K' x' hX hT ha heq hind
  have hu : AlgebraicIndependent ℚ (w729816 S x') := hY.comp Sum.inl Sum.inl_injective
  have hconst : ∀ k, algebraMap X.K K' (X.c (X.j k)) = x' (.inl (a k)) := by
    intro k
    have h := heq (.inl (a k)) (by simp [w799342])
    simp only [w190533, Sum.elim_inl] at h
    split_ifs at h with h1
    · have hk : h1.choose = k := a.injective h1.choose_spec
      rw [hk] at h
      simp [w289150.y] at h
      exact (sub_eq_zero.1 h).symm
    all_goals exact absurd ⟨k, rfl⟩ h1
  refine trans K' (X.γ ⊕ S.γ) S.U S.T (w297822 X S x') (w729816 S x') (w282623 X S x') hY ?_ ?_ ?_
  · intro k
    exact IntermediateField.subset_adjoin _ _ ⟨.inr k, rfl⟩
  · rintro (k | j)
    · have hle : gen (X.c ∘ X.j) ≤ w540076 (algebraMap X.K K') (gen (w729816 S x')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨k', rfl⟩
        show algebraMap X.K K' (X.c (X.j k')) ∈ gen (w729816 S x')
        rw [hconst]
        exact IntermediateField.subset_adjoin _ _ ⟨⟨a k', ha k'⟩, rfl⟩
      exact w807917 (algebraMap X.K K') (fun y hy => hle hy) (w283887 X g hX k)
    · exact w592472 hu (hU j)
  · let φ := algebraMap X.K K'
    let ι : Fin X.m ⊕ Fin X.s → S.U ⊕ S.T := Sum.elim (fun k => .inl ⟨a k, ha k⟩) fun i => .inr ⟨.inl i, hT i⟩
    have hι : Function.Injective ι := by
      rintro (k | i) (k' | i') h <;> simp [ι] at h ⊢
      all_goals exact h
    have w003583 : ∀ t, w263211 X S x' (ι t) = φ (X.y t) := by
      rintro (k | i)
      · simp [ι, w263211, w729816, w289150.y, φ, hconst]
      · simp [ι, w263211, w282623, w289150.y, φ]
    let M : Subfield K' := (algebraicClosure (gen (w263211 X S x')) K').toSubfield
    have hmem : ∀ z, w854558 e (w263211 X S x') z → z ∈ M := fun z hz =>
      mem_algebraicClosure_iff.2 (w592472 hY hz)
    have hK : ∀ f : X.K, φ f ∈ M := by
      intro f
      have hle : gen (Sum.elim X.c X.w) ≤ w540076 φ M := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        show φ (Sum.elim X.c X.w i) ∈ M
        refine mem_algebraicClosure_iff.2 (w592472 (g := g) hY ?_)
        have hs : w854558 g X.y (Sum.elim X.c X.w i) := by
          rcases i with k | l
          · exact hX.size.1 k
          · exact hX.size.2.1 l
        exact w947678 g g _ _ X.K K' φ ι X.y (w263211 X S x') _ hι w003583 le_rfl hs
      exact hle (hX.top ▸ IntermediateField.mem_top)
    have hN : IntermediateField.adjoin X.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact hmem _ (w264725 l)
    intro z
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : z ∈ _))

end w439130.v262029.w374723.w838338
