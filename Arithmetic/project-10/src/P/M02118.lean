module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem w235224 {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hP : w486777 (Gamma0 M) a c L) (hw : w703991 M a c L k w) :
    ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ), (∀ i, ρ i ∈ ModularGroup.fd) ∧
      (∀ i, c * w924160 a ((q i).out⁻¹ • ρ i) - w ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j := by
  obtain ⟨τ, w781119, w634432⟩ := hw
  choose g hg using fun i => ModularGroup.exists_smul_mem_fd (τ i)
  set q : Fin k → SL(2, ℤ) ⧸ Gamma0 M := fun i => (g i : SL(2, ℤ) ⧸ Gamma0 M)
  have hmem : ∀ i, (q i).out⁻¹ * g i ∈ Gamma0 M := fun i =>
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (q i))
  have w167635 : ∀ i, (q i).out⁻¹ • (g i • τ i) = ((q i).out⁻¹ * g i) • τ i := fun i =>
    (mul_smul _ _ _).symm
  refine ⟨q, fun i => g i • τ i, hg, fun i => ?_, fun i j γ hγ hij => ?_⟩
  · rw [w167635 i]
    have h1 := hP _ (hmem i) (τ i)
    have h2 := w781119 i
    have : (c : ℂ) * w924160 a (((q i).out⁻¹ * g i) • τ i) - w =
        c * (w924160 a (((q i).out⁻¹ * g i) • τ i) - w924160 a (τ i)) + (c * w924160 a (τ i) - w) := by
      ring
    rw [this]
    exact Submodule.add_mem _ h1 h2
  · simp only [w167635] at hij
    rw [← mul_smul] at hij
    apply w634432 i j (((q j).out⁻¹ * g j)⁻¹ * (γ * ((q i).out⁻¹ * g i)))
    · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem j)) (Subgroup.mul_mem _ hγ (hmem i))
    · rw [mul_smul, hij, ← mul_smul, inv_mul_cancel, one_smul]

end w387988
