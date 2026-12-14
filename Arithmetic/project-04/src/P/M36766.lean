module
public import P.M89596
public import P.M80843
public import P.M69701

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem w500143 {B : ℕ → ℕ} (hB : w873721 B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : w182528 W) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ w316265 W} (he : w900482 W p e)
    (H : Subgroup (GL (Fin 2) (ZMod p))) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0)
    (hH : ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) {m : ℕ}
    (hm : finrank ℚ F * (H.comap (w951080 he)).index ≤ m) : p ≤ B m := by
  classical
  obtain ⟨E, hEfin, hE⟩ := w732240 he
  have w695223 : E.fixingSubgroup ≤ H.comap (w951080 he) := fun σ hσ => by
    have h1 : w951080 he σ = 1 := MonoidHom.mem_ker.mp (hE hσ)
    rw [Subgroup.mem_comap, h1]
    exact H.one_mem
  obtain ⟨F', w249712, w455903, w376165⟩ := w009944 E _ w695223
  have w710571 : p • v = 0 := by
    ext i
    simp
  have hT : addOrderOf (e v) = p := by
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime w710571 w573381
  have hstab : ∀ σ ∈ F'.fixingSubgroup, w465311 W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hH _ (w376165 hσ)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    rw [w342285 he σ v, hc, natCast_zsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have key := w900283 hB hΔ hW F' (e v) hstab
    (le_trans (Nat.mul_le_mul_left _ w455903) hm)
  rwa [hT] at key

end w387988.v622112
