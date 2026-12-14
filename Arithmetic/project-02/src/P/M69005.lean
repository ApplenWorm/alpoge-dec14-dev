import P.M74193

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial w387988.w430892

theorem w186929 : w147984 := by
  intro ext embeds w858687 w961102 K _ G
  obtain ⟨r, n, ρ, T, X, ψ, hρ, w003287, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, w694965, hφ, h0, hΛ, w155384⟩ := embeds K r (Fin n) ρ hρ T w003287 G.t X
  obtain ⟨H, span, closed, hH⟩ := w858687 K r' (Fin n') ρ' w694965 T' o e h0 ω h hΛ w155384
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.w300491 R),
      (ψ' S (T'.map f P)).toMul.left = w756521 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨⟨c, hc, w721131⟩, w469651⟩ := w961102 K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, w842380⟩ := hH v864631
  refine ⟨r', n', c, ρ', ω, H, (ψ' v864631).symm.trans eL, w694965, span, closed,
    fun o => (hΛ o).trans (hc o).symm, fun P y => ?_, fun X hX => ?_⟩
  · rw [AddEquiv.trans_apply, w842380, w721131, AddEquiv.apply_symm_apply]
    rfl
  · obtain ⟨n'', σ, w845741, hσ⟩ := w469651 X hX
    refine ⟨n'', σ, w845741, fun P => ?_⟩
    have hQ := (w842380 ((ψ' v864631).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' v864631).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' v864631).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply] at key
    exact key

end w630365.w167906
