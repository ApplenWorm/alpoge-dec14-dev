import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter v861911 w919280

namespace v307400
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f : X.functionField} {a b : L}

theorem w334733 (hV : w189488) (h : v230335 p f a) (h' : v230335 p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem w582849 (hV : w189488) (h : v230335 p f a) : a ≠ 0 ↔ w784698 (v586620 p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem w092835 (h : f ∈ w461946 (v586620 p)) : ∃ a, v230335 p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

end v307400
open v307400

theorem w164819 : w342371 := by
  intro hK Φ 𝒰 E _ K _ e p he
  have : IsLocallyNoetherian Φ.X := LocallyOfFiniteType.isLocallyNoetherian (Φ.π ≫ Φ.b)
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  have : IsNoetherian Φ.X := {}
  have hV := hK.w253152
  obtain ⟨q, h1, h2⟩ := hK.w061115 Φ.X 𝒰 E K e p he
  have heq : ∀ w w', e w = e w' ↔ ∀ᶠ k in 𝒰, w k = w' k := fun w w' => by
    rw [← sub_eq_zero, ← map_sub, he.2]
    simp only [Pi.sub_apply, sub_eq_zero]
  have h3 : ∀ U : Φ.X.Opens, (∀ᶠ k in 𝒰, v586620 (p k) ∈ U) → v586620 q ∈ U := fun U hU => by
    obtain ⟨V, hA, hq, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.X.isBasis_affineOpens
      (show v586620 q ∈ (⊤ : Φ.X.Opens) from trivial)
    have hg : genericPoint Φ.X ∈ V := ((genericPoint_spec Φ.X).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq⟩
    obtain ⟨s, hs, hf, hc⟩ := (TopologicalSpace.NoetherianSpace.isCompact
      ((U : Set Φ.X) ∩ V)).elim_finite_subcover_image
      (b := {g : Γ(Φ.X, V) | Φ.X.basicOpen g ≤ U}) (fun g _ => (Φ.X.basicOpen g).isOpen) fun x hx => by
        obtain ⟨g, hg, hx'⟩ := IsAffineOpen.exists_basicOpen_le hA ⟨x, hx.1⟩ hx.2
        exact Set.mem_biUnion hg hx'
    obtain ⟨g, hgs, w000881⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := 𝒰)
      (s := fun g => {k | v586620 (p k) ∈ Φ.X.basicOpen g}) hf).1 ((hU.and (h1 V hq)).mono fun k hk =>
        let ⟨g, g1, g2⟩ := Set.mem_iUnion₂.1 (hc hk)
        Set.mem_iUnion₂.2 ⟨g, g1, g2⟩)
    have hu := (hK.w546907 Φ.X).2.2 V hg g
    obtain ⟨z, hz⟩ := w092835 (hu _ hq).1
    obtain ⟨w, rfl, hw⟩ := h2 _ z hz
    refine hs hgs ((hu _ hq).2.1 ((w582849 hV hz).1 fun h0 => ?_))
    obtain ⟨k, hk⟩ := ((hw.and ((he.2 w).1 h0)).and w000881).exists
    exact (w582849 hV hk.1.1).2 ((hu _ (Φ.X.basicOpen_le g hk.2)).2.2 hk.2) hk.1.2
  refine ⟨q, fun U => ⟨h1 U, h3 U⟩, fun f w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w', e1, e2⟩ := h2 f _ h
    exact (e2.and ((heq _ _).1 e1)).mono fun k hk => hk.2 ▸ hk.1
  · obtain ⟨z, hz⟩ := w092835 (h3 ⟨_, ((hK.w546907 Φ.X).1 f).1⟩ (h.mono fun k ⟨a, ha, _⟩ => ⟨a, ha⟩))
    obtain ⟨w', rfl, e2⟩ := h2 f z hz
    rwa [(heq w w').2 ((h.and e2).mono fun k hk => w334733 hV hk.1 hk.2)]

end w439130.w285463.v296206
