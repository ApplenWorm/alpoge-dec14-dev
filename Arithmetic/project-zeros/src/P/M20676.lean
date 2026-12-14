module

public import P.M58662
public import P.M05175
public import P.M62342
public import P.M29129
public import P.M33739
public import P.M52468
public import P.M19830
public import P.M53769
public import P.M81545
public import P.M30947
public import P.M62316
public import P.M40517
public import P.M71019
public import P.M44806

@[expose] public section

namespace w920300

open NumberField

noncomputable section

theorem w619974 (hG : w550716) (hH : w632576) (w512847 : w230043) (hR : w590000)
    (w051453 : w883580.w697485)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (v478720 (w883580.w761053 L)) → w285283 (w883580.w761053 L)) :
    w934547 := by
  obtain ⟨hB, w883164, w731079, w572634, hMI, w006444, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := w134787.w070653 K L
  obtain ⟨W, _, _, _, ρ', w694965, hdim⟩ := w134787.w803524 (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, w554030⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, w701386 M ρ g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g := fun g => by
    rw [← w694965 g, w554030 g]
  have hpos : w254530 (w701386 M ρ) := fun θ hθ => by
    have h := w883164 Gal(M/ℚ) W ρ' θ hθ
    simp_rw [w694965] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, w701386 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← w006444 Gal(M/ℚ) W ρ']
    simp_rw [w694965]
  have hE : ∀ D : v478720 (w883580.w761053 M), ∑ σ, D.v384309 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.v384309 γ σ).re) → ∀ γ : ℝ, w959766 (D.v384309 γ) :=
    fun D h0 _ γ => D.w184098 (hQ M ⟨D⟩) (w883580.w001988 M) h0 γ
  obtain ⟨f, hf, hfz, hfe⟩ := w930170.w991658 hH hR w512847 w051453 w572634 w731079 hMI hE H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := v335278.w434123 ρ P hP hs
  rwa [w669657 (M := M) ρ hs, hfe s hs] at h

theorem w948377 (hG : w550716) (hH : w632576) (w512847 : w230043)
    (hR : w590000) (w051453 : w883580.w697485)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (v478720 (w883580.w761053 L)) → w285283 (w883580.w761053 L)) :
    w165825 := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨fun v => v335278.w499763 ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := w619974 hG hH w512847 hR w051453 hQ K L V ρ P hP
  exact ⟨f, hf, hfe⟩

theorem w831666 (hG : w550716) (hH : w632576) (w512847 : w230043)
    (hR : w590000) (w051453 : w883580.w697485)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (v478720 (w883580.w761053 L)) → w285283 (w883580.w761053 L)) :
    w305450 := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => v335278.w499763 ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := w619974 hG hH w512847 hR w051453 hQ K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg⟩ := hnt
      apply hg
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

end

end w920300
