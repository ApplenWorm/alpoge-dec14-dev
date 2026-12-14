module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

private theorem w257566 {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]}
    {W : WeierstrassCurve ℤ_[p]} (hE : E.Δ ≠ 0) (hW : w990196 W E) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hE h

theorem w328719 : w437978 := by
  intro w063938 w690977 p _ E hE W κ hW hκ
  have hbound := w690977 p W κ (w257566 hE hW) hκ
  have w289654 : w125112 E = {W.Δ.valuation + 1 - κ.w514445} := by
    ext f
    refine ⟨?_, fun hf => ⟨W, κ, hW, hκ, by rw [Set.mem_singleton_iff.mp hf]; omega⟩⟩
    rintro ⟨W', κ', hW', hκ', hf⟩
    obtain ⟨rfl, w573381⟩ := w063938 p E hE W W' κ κ' hW hW' hκ hκ'
    rw [Set.mem_singleton_iff]
    omega
  rw [w171622, w289654, csInf_singleton]
  omega

end w387988.w007212
