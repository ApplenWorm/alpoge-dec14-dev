module
public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField

attribute [-instance] w596018.v398430

private lemma w759341 :
    w356589.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2))).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)))

private lemma w602924 {X : Scheme} (D : X.IdealSheafData) {x : X}
    (hxD : x ∈ D.support) {U : X.affineOpens} (hxU : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ D.ideal U) :
    X.presheaf.germ U.1 x hxU f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X f x hxU]
  exact (Scheme.mem_zeroLocus_iff X _ x).1 ((D.mem_support_iff_of_mem hxU).1 hxD) f hf

theorem w980090 : w423836 := by
  intro w214820
  refine ⟨⟨3, w759341⟩, ?_⟩
  intro x hx b hb
  obtain ⟨h, w477261, w107972⟩ := w214820 b
  have hmem : h ∈ w380778.ideal (w337898 b) :=
    w477261 ▸ Ideal.subset_span rfl
  exact ⟨_, w602924 w380778 hx hb hmem, w107972 x hb⟩

end w439130.V.w052580
