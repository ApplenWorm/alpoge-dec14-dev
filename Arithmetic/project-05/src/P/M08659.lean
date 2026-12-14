module
public import P.M45519
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w525055
open MvPolynomial w439130.V.w618655

private theorem w718259 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {e : ℕ} {v : σ → A} (h : w536890 e fun i => f (v i)) : w536890 e v := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  rw [map_zero, ← hz]
  exact (w883088.w075495 f.toIntAlgHom v H).symm

theorem w278811 (S : w192698) {g : ℕ} {θ : S.k} (hA : S.v214945 g θ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.w470033 g Z w737203 ζ T₀ ∧ S.w213036 Z = Set.univ ∧ IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := by
  obtain ⟨-, -, K, _, _, _, _, Z, w737203, ζ, T₀, w512847, hloc⟩ := hA
  let K₀ := IntermediateField.adjoin S.E (Set.range ζ)
  let w183258 : Fin (S.r + 1) → K₀ := fun l => ⟨ζ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have w868186 : S.ω.w402805 w737203 w183258 := by
    refine ⟨w512847.1.1, Subtype.ext w512847.1.2.1, fun i => Subtype.val_injective ?_⟩
    have := w883088.w075495 (K₀.val.restrictScalars S.k) w183258 (S.ρ i)
    exact this.symm.trans (w512847.1.2.2 i)
  obtain ⟨Z₀, w901225⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous w868186.2.2
    ⟨w737203, w868186.1, by rw [w868186.2.1]; exact one_ne_zero⟩
  have w428092 : S.G.map S.homogeneous (K₀.val.restrictScalars S.k) Z₀ = Z :=
    w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ w901225) w512847.2.1
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, Z₀, w737203, w183258, T₀,
    ⟨w868186, w901225, AlgebraicIndependent.of_comp K₀.val w512847.2.2.1, fun l => ?_⟩, ?_, ?_⟩
  · refine w718259 K₀.val.toRingHom K₀.val.toRingHom.injective ?_
    have h := w512847.2.2.2 l
    unfold w854558 at h
    convert h using 2 with o
    rcases o with _ | o <;> rfl
  · rw [← S.w052213 K₀.val Z₀, w428092, hloc]
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem w292994 (S : w192698) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.v294081 K₀} {w737203 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    (hζ : S.ω.w402805 w737203 ζ) (w512847 : Z.v753664 ζ) (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤)
    (w336062 : S.w213036 Z = Set.univ) (Ω : Type) [Field Ω] [Algebra K₀ Ω] [IsAlgClosure K₀ Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω]
    (c : S.G.v294081 S.E) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
      S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω c := by
  have hc : c ∈ S.w885065 Z := (S.w594019 Z c).2 fun p _ => by rw [w336062]; exact Set.mem_univ _
  obtain ⟨τ, hτ⟩ := w192698.v129616.w428862 S ⟨w737203, ζ, hζ, w512847, hgen⟩
  set t : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨c, hc⟩)
  have ht : S.G.map S.homogeneous ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ c := hτ _
  let e : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (t : K₀ ≃+* K₀)
  have he : ∀ x : K₀, e (algebraMap K₀ Ω x) = algebraMap K₀ Ω (t x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x
  let σ : Ω ≃ₐ[S.E] Ω := AlgEquiv.ofRingEquiv (f := e) fun a => by
    rw [IsScalarTower.algebraMap_apply S.E K₀ Ω, he, t.commutes]
  refine ⟨σ, ?_⟩
  have hcomp : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k K₀ Ω) =
      (IsScalarTower.toAlgHom S.k K₀ Ω).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => he x
  have hconst : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) (S.const K₀ c) = S.const Ω c := by
    have e : (IsScalarTower.toAlgHom S.k K₀ Ω).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
        IsScalarTower.toAlgHom S.k S.E Ω :=
      AlgHom.ext fun a => (IsScalarTower.algebraMap_apply S.E K₀ Ω a).symm
    unfold w192698.const
    rw [S.G.v708928, e]
  rw [S.G.v708928, hcomp, ← S.G.v708928, ht, map_add, hconst]

end w387988.w430892.w525055
