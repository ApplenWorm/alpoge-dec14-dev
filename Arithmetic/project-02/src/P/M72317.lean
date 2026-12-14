import P.M38789
import P.M50120

noncomputable section

namespace w439130.w902588.w647378.w811482

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [w030724 k F] [w030724 k' F']

theorem w852953 (c : w325526) (P' : w877358 k' F') (h : ∀ f, P'.v494659 0 (algebraMap F F' f)) :
    P'.R.comap (algebraMap F F') = ⊤ := by
  ext f
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact (c.w130204 k' F' P' _).mpr (h f)


theorem v109832 (c : w325526) (hce : w643451 k F k' F') (P : w877358 k F) (P' : w877358 k' F') :
    P'.R.comap (algebraMap F F') = P.R ↔ ∀ f, P'.v121985 (algebraMap F F' f) = P.v121985 f := by
  have w618899 := c.w318391 k F k' F' ‹_› ‹_› hce
  constructor
  · intro h
    rcases w618899.1 P' with ⟨P0, h0, w472461⟩ | hreg
    · have : P0 = P := w877358.w906786 (h0.symm.trans h)
      subst this
      exact w472461
    · exact absurd (h.symm.trans (w852953 c P' hreg)) P.ne_top
  · intro h
    ext f
    rw [ValuationSubring.mem_comap, c.w130204 k' F' P', c.w130204 k F P]
    by_cases hf : f = 0
    · subst hf
      simp [w877358.v494659]
    · have hf' : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hf
      rw [w877358.w428718 _ hf', w877358.w428718 _ hf, h f]


theorem w685660 (c : w325526) (hce : w643451 k F k' F') (P' : w877358 k' F') :
    (∃ P : w877358 k F, ∀ f, P'.v121985 (algebraMap F F' f) = P.v121985 f) ∨
      ∀ f, P'.v494659 0 (algebraMap F F' f) := by
  rcases (c.w318391 k F k' F' ‹_› ‹_› hce).1 P' with ⟨P0, -, w472461⟩ | hreg
  · exact Or.inl ⟨P0, w472461⟩
  · exact Or.inr hreg


theorem w121487 (c : w325526) (hce : w643451 k F k' F') (P : w877358 k F) :
    ∃! P' : w877358 k' F', ∀ f, P'.v121985 (algebraMap F F' f) = P.v121985 f := by
  obtain ⟨P', hP', huniq⟩ := (c.w318391 k F k' F' ‹_› ‹_› hce).2 P
  exact ⟨P', (v109832 c hce P P').mp hP', fun Q hQ => huniq Q ((v109832 c hce P Q).mpr hQ)⟩


theorem w850019 (c : w325526) (hce : w643451 k F k' F')
    (w745081 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (algebraMap F F' ∘ v))
    (E : v211053 k F) (E' : v211053 k' F')
    (h1 : ∀ P P', (∀ f, P'.v121985 (algebraMap F F' f) = P.v121985 f) → E' P' = E P)
    (h2 : ∀ P', (∀ f, P'.v494659 0 (algebraMap F F' f)) → E' P' = 0) :
    w169090 k' E' = .span k' (algebraMap F F' '' w169090 k E) := by
  have w618899 := c.w318391 k F k' F' ‹_› ‹_› hce
  have := c.w581873 k F E
  have := c.w581873 k' F' E'
  have hrank := c.w924419 k F k' F' ‹_› ‹_› hce E E'
    (fun P P' h => h1 P P' ((v109832 c hce P P').mp h))
    (fun P' h => by
      rcases w618899.1 P' with ⟨P0, h0, -⟩ | hreg
      · exact absurd h0 (h P0)
      · exact h2 P' hreg)
  have hle : Submodule.span k' (algebraMap F F' '' w169090 k E) ≤ w169090 k' E' := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, c.w335429 k' F' E']
    rw [SetLike.mem_coe, c.w335429 k F E] at hf
    intro P'
    by_cases w029106 : f = 0
    · subst w029106
      simp [w877358.v494659]
    have w260546 : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr w029106
    rcases w618899.1 P' with ⟨P0, -, w472461⟩ | hreg
    · rw [h1 P0 P' w472461, w877358.w428718 _ w260546, w472461]
      exact (w877358.w428718 _ w029106).mp (hf P0)
    · rw [h2 P' hreg, neg_zero]
      exact hreg f
  let b := Module.finBasis k (w169090 k E)
  let v : Fin (Module.finrank k (w169090 k E)) → F := fun i => (b i : F)
  have w573381 : LinearIndependent k v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have w239453 : ∀ (r : k) (g : F), algebraMap F F' (r • g) = algebraMap k k' r • algebraMap F F' g := by
    intro r g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have w477261 : Submodule.span k' (algebraMap F F' '' w169090 k E) =
      Submodule.span k' (Set.range (algebraMap F F' ∘ v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have h := congrArg (w169090 k E).subtype (b.sum_repr ⟨f, hf⟩)
        rw [map_sum] at h
        simp only [map_smul, Submodule.subtype_apply] at h
        exact h.symm
      rw [SetLike.mem_coe, hsum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [w239453]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, (b i).2, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hrank, w477261, finrank_span_eq_card (w745081 _ v w573381), Fintype.card_fin]


theorem w057574 (c : w325526) (hce : w643451 k F k' F') (d : Derivation ℤ k k)
    (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (hl : w076961 d a)
    (hd : ∀ x, d' (algebraMap k k' x) = algebraMap k k' (d x)) :
    ∃ a' : Derivation ℤ F' F', w076961 d' a' ∧ ∀ f, a' (algebraMap F F' f) = algebraMap F F' (a f) := by
  obtain ⟨A, hA1, hA2⟩ := (c.w344384 k F k' F' ‹_› ‹_› hce).2 a d' d hl hd
  exact ⟨A, hA2, hA1⟩


end

end w811482

open w811482 in
theorem w749697 : w009079 := by
  intro c k F k' F' _ _ _ _ _ _ _ _ i j hij
  let : Algebra k k' := i.toAlgebra
  let : Algebra F F' := j.toAlgebra
  let : Algebra k F' := (j.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq hij.comm
  have hinj : Function.Injective (v069138 k F k' F') :=
    w064692 c.w521761 hij.free
  have hgen : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := hij.gen
  have hF' : w030724 k' F' := w685153 hinj hgen
  have hce : w643451 k F k' F' :=
    ⟨hgen, fun a b h => hinj (by rwa [w888820, w888820])⟩
  have w745081 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v →
      LinearIndependent k' (algebraMap F F' ∘ v) := fun ι v w573381 => w939955 hinj v w573381
  exact ⟨hF', c.w680357 k F k' F' ‹_› hF' hce, fun x hx => w126491 hinj x hx, w745081,
    w685660 c hce, w121487 c hce, fun E E' h1 h2 => w850019 c hce w745081 E E' h1 h2,
    fun d a d' hl hd => w057574 c hce d a d' hl hd⟩


end w439130.w902588.w647378
