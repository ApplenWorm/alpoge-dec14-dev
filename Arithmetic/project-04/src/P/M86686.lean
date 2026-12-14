module
public import P.M09727
public import P.M41105

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem w971976 {B : ℕ → ℕ} (hB : w873721 B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (w672386 : w182528 W) {d : ℕ} (hd : finrank ℚ F ≤ d) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (w640087 : w891620 X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, w891620 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    X₀.det ≤ B (60 * d ^ 2) := by
  obtain ⟨P, w472461, hstab⟩ := w105655 f hΔ a b w640087 hgen
  rcases le_or_gt X₀.det 0 with hle | hlt
  · exact hle.trans (Int.natCast_nonneg _)
  have hP : 0 < addOrderOf P := by exact_mod_cast w472461 ▸ hlt
  set w490593 : IntermediateField ℚ L := a.toRatAlgHom.fieldRange
  set w702044 : IntermediateField ℚ L := b.toRatAlgHom.fieldRange
  set K : IntermediateField ℚ L := w490593 ⊔ w702044
  have w207513 : ∀ y, a y ∈ K := fun y => le_sup_left (a := w490593) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have w597214 : ∀ y, b y ∈ K := fun y => le_sup_right (b := w702044) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have w143579 : finrank ℚ w490593 = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have w600512 : finrank ℚ w702044 = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have w795580 : finrank ℚ K ≤ 60 * d ^ 2 := by
    refine (IntermediateField.finrank_sup_le w490593 w702044).trans ?_
    rw [w143579, w600512]
    calc finrank ℚ F * finrank ℚ F ≤ d * d := Nat.mul_le_mul hd hd
      _ ≤ 60 * d ^ 2 := by nlinarith
  let f' : F →+* K := a.codRestrict K w207513
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hf : κ.comp f' = f.ι.comp a := RingHom.ext fun _ => rfl
  have hbound := w268682 hB hΔ w672386 (f.ι.comp a) f' κ hf w795580 P hP
    fun τ h hτ => hstab τ h (fun y => hτ ⟨a y, w207513 y⟩) (fun y => hτ ⟨b y, w597214 y⟩)
  rw [← w472461]
  exact_mod_cast hbound

end w387988.v622112
