module
public import P.M48503
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w147652
open MvPolynomial w439130.V.w618655

variable (S : w192698) {K₀ Ω : Type} [Field K₀] [Algebra S.E K₀] [Field Ω] [CharZero Ω] [Algebra K₀ Ω]
  [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]

abbrev w831373 (ζ : Fin (S.r + 1) → K₀) (T : Finset (Fin (S.r + 1))) : Empty ⊕ T → Ω :=
  Sum.elim (fun i : Empty => algebraMap S.E Ω i.elim) fun t : T => algebraMap K₀ Ω (ζ t)

theorem w484115 {g : ℕ} {ζ : Fin (S.r + 1) → K₀} {T : Finset (Fin (S.r + 1))}
    (hind : AlgebraicIndependent S.E fun t : T => ζ t) (hsize : ∀ l, w854558 g (fun t : T => ζ t) (ζ l)) :
    AlgebraicIndependent ℚ (w831373 S (Ω := Ω) ζ T) ∧
      (∀ x : Ω, x ∈ (algebraMap S.E Ω).range ↔ IsAlgebraic (gen fun i : Empty => algebraMap S.E Ω i.elim) x) ∧
      ∀ l, w854558 g (w831373 S (Ω := Ω) ζ T) (algebraMap K₀ Ω (ζ l)) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨?_, fun x => ?_, fun l => ?_⟩
  · have h1 : AlgebraicIndependent ℚ fun t : T => ζ t :=
      hind.restrictScalars (algebraMap ℚ S.E).injective
    have h2 := h1.map' (f := (algebraMap K₀ Ω).toRatAlgHom) (algebraMap K₀ Ω).injective
    have hinj : Function.Injective (Sum.elim (fun i : Empty => i.elim) id : Empty ⊕ T → T) := by
      rintro (⟨⟨⟩⟩ | a) (⟨⟨⟩⟩ | b) h
      exact congrArg Sum.inr h
    convert h2.comp _ hinj using 1
    funext s
    rcases s with ⟨⟨⟩⟩ | s
    rfl
  · have hbot : gen (fun i : Empty => algebraMap S.E Ω i.elim) = ⊥ := by
      simp [gen, Set.range_eq_empty]
    rw [hbot]
    haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ Ω) := Algebra.IsAlgebraic.of_finite ℚ _
    rw [← Algebra.IsAlgebraic.isAlgebraic_iff ℚ (⊥ : IntermediateField ℚ Ω)]
    constructor
    · rintro ⟨e, rfl⟩
      have he : IsAlgebraic ℚ e := by
        haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
        haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
        exact Algebra.IsAlgebraic.isAlgebraic e
      exact he.algebraMap
    · intro hx
      have hxE : IsIntegral S.E x := (hx.isIntegral).tower_top
      haveI : Algebra.IsIntegral S.E (Algebra.adjoin S.E {x}) :=
        Algebra.IsIntegral.adjoin fun y hy => (Set.mem_singleton_iff.1 hy) ▸ hxE
      obtain ⟨e, he⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := S.E)
        (K := Algebra.adjoin S.E {x})).2 ⟨x, Algebra.subset_adjoin rfl⟩
      exact ⟨e, congrArg Subtype.val he⟩
  · obtain ⟨H, hH, hb, hz⟩ := hsize l
    have hinj : Function.Injective (Option.map (Sum.inr : T → Empty ⊕ T)) := Option.map_injective Sum.inr_injective
    refine ⟨rename (Option.map Sum.inr) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
      (w951798 _ (Option (Empty ⊕ T)) g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    have : ((fun o : Option (Empty ⊕ T) => o.elim (algebraMap K₀ Ω (ζ l)) (w831373 S ζ T)) ∘
        Option.map Sum.inr) = algebraMap K₀ Ω ∘ fun o : Option T => o.elim (ζ l) fun t => ζ t := by
      funext o; rcases o with _ | o <;> rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem w872925 {F : Type} [CommRing F] {e : ℕ} {x : F}
    (h : w854558 e (fun i : Empty => i.elim) x) : w536890 e fun _ : Unit => x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Option Empty => ()) := by
    rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) -; rfl
  refine ⟨rename (fun _ => ()) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
    (w951798 _ Unit e e H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o; rcases o with _ | ⟨⟨⟩⟩; rfl

end w387988.w430892.w147652
