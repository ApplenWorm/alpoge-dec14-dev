module
public import P.M87857
public import P.M49385
public import P.M02102
public import P.M12194
public import P.M14703

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain IntermediateField Module

def w959333 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ g →
    ∃ T : Finset (MvPolynomial (Fin 2) F),
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
        [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
        Algebra.IsPushout F K (AlgebraicClosure F) L → w563048.V.w523590 (AlgebraicClosure F) L →
        w563048.V.w236986 (AlgebraicClosure F) L = g → (∀ l ∉ S, w127933 K (AlgebraicClosure F) L l) →
          ∃ G ∈ T, Irreducible G ∧ Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G}))

theorem w127959 {F K k L σ : Type} [Field F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L]
    [IsScalarTower F k L] [Algebra.IsPushout F K k L] [w563048.V.w523590 k L] {z : σ → K}
    (hz : adjoin F (Set.range z) = ⊤) : ∃ i, Transcendental F (z i) := by
  by_contra! h
  have htop := w607619 k L hz
  have hle : adjoin k (algebraMap K L '' Set.range z) ≤ algebraicClosure k L := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (((not_not.mp (h i)).algebraMap (A := L)).tower_top k)
  obtain ⟨t, ht, -⟩ := w563048.V.w523590.ex (k := k) (F := L)
  have hmem : t ∈ algebraicClosure k L := hle (htop ▸ mem_top)
  exact ht (mem_algebraicClosure_iff.mp hmem)

theorem w554797 (h : w693092) : w959333 := by
  intro F _ _ g S hg
  obtain ⟨A, hA⟩ := h g (finrank ℚ F) hg
  refine ⟨(w614404 F (8 * g - 8) (A * w969218 F S)).toFinset, ?_⟩
  intro K L _ _ _ _ _ _ _ _ hp hf hgen hS
  obtain ⟨z, G, hz, hG, h0, hd, hh⟩ := hA F rfl K L hp hf hgen S hS
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨hd, hh⟩, hG, w198547 hz ?_⟩
  exact w580320
    (w127959 (k := AlgebraicClosure F) (L := L) hz) hG h0

theorem w326786 (h : w162056) : w959333 :=
  w554797 (w782542 h)

end w439130.w250134
