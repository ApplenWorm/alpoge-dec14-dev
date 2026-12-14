module

public import P.M58662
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

@[expose] public section

namespace w920300

open NumberField

noncomputable section

theorem w669657 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] [IsGalois ℚ M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) {s : ℂ} (hs : 1 < s.re) :
    w258296 (w682963 ρ) s = w258296 (K := ℚ) (w701386 M ρ) s := by
  unfold w701386
  rw [v335278.w677200 _ hs]
  unfold w258296 w365565
  congr 1
  funext vj
  rw [v335278.w625588 (w682963 ρ) vj.1 (vj.2 + 1) (by omega)]

theorem w347739 (hG : w550716) (hH : w632576) (w512847 : w230043)
    (hR : w590000) (w051453 : w883580.w697485) : w986402 := by
  obtain ⟨hB, -, -, w572634, hMI, w006444, hInv, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := w134787.w070653 K L
  obtain ⟨W, _, _, _, ρ', w694965, hdim⟩ := w134787.w803524 (M := M) hI ρ
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, w701386 M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← w006444 Gal(M/ℚ) W ρ']
    simp_rw [w694965]
  have hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ w396723 w536022 : ℕ,
      (w701386 M ρ 1 + w701386 M ρ τ) / 2 = w396723 ∧
      (w701386 M ρ 1 - w701386 M ρ τ) / 2 = w536022 ∧ Module.finrank ℂ ρ.invariants ≤ w396723 := by
    intro τ hτ
    obtain ⟨a, b, h1, h2, h3⟩ := hInv Gal(M/ℚ) W ρ' τ hτ
    refine ⟨a, b, ?_, ?_, hdim ▸ h3⟩
    · rw [← w694965, ← w694965, h1, h2]
      ring
    · rw [← w694965, ← w694965, h1, h2]
      ring
  by_cases h1 : Module.finrank ℂ V = 1
  · obtain ⟨ψ, hψ⟩ := w134787.w962532 (M := M) ρ h1
    obtain ⟨f, g, hf, hg, hg0, w101753, hfz, hfe, hg1⟩ :=
      w930170.w942415 hH hR w512847 w051453 w572634 hMI (ι := Unit) (fun _ => w229611 K M) (fun _ => ψ)
        (fun _ => 1) (w701386 M ρ) (fun x => by simp [hψ x]) _ hm hN
    refine ⟨f, g, hf, hg, hg0, w101753, hfz, fun s hs => ?_, fun _ => hg1 fun _ => zero_le_one⟩
    have h := v335278.w434123 ρ P hP hs
    rwa [w669657 (M := M) ρ hs, hfe s hs] at h
  · obtain ⟨ι, _, H, ψ, n, w554030⟩ := hB Gal(M/ℚ) W ρ'
    have hχ : ∀ g, w701386 M ρ g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g := fun g => by
      rw [← w694965 g, w554030 g]
    obtain ⟨f, g, hf, hg, hg0, w101753, hfz, hfe, -⟩ :=
      w930170.w942415 hH hR w512847 w051453 w572634 hMI H ψ n _ hχ _ hm hN
    refine ⟨f, g, hf, hg, hg0, w101753, hfz, fun s hs => ?_, fun h => absurd h h1⟩
    have h := v335278.w434123 ρ P hP hs
    rwa [w669657 (M := M) ρ hs, hfe s hs] at h

theorem w551064 (w512847 : w230043) (w051453 : w883580.w697485) : w740790 :=
  w930170.w012975 w512847 w051453

end

end w920300
