module

public import P.M78254

@[expose] public section

namespace w387988

private noncomputable def w724087 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma w711467 {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (w724087 L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, w724087]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private lemma w815008 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (w724087 L hc).G n = c ^ n * L.G n := by
  let e : L.lattice ≃ (w724087 L hc).lattice :=
    { toFun l := ⟨l / c, (w711467 hc).mpr <| by
        rw [mul_div_cancel₀ _ hc]; exact l.2⟩
      invFun l := ⟨c * l, (w711467 hc).mp l.2⟩
      left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
      right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / c : ℂ) ^ n)⁻¹ = c ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

theorem w703691 : w879678 := by
  intro L c hc
  refine ⟨w724087 L hc, fun z ↦ w711467 hc, ?_⟩
  simp only [w027482, PeriodPair.g₂, PeriodPair.g₃, w815008]
  ring

end w387988
