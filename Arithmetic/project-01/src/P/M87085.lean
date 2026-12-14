import P.M09559
import P.M49481
import P.M37638
import P.M18501

namespace v790910

open NumberField w217432 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : w870640}

theorem w967872 (A : w589644 K) : w921563 (AddMonoidHom.id (w207321 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem w921563.comp {A : w589644 K} {B : w589644 F} {C : w589644 M} {ψ : w207321 B →+ w207321 C}
    {φ : w207321 A →+ w207321 B} (hψ : w921563 ψ) (hφ : w921563 φ) : w921563 (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem w921563.add {A : w589644 K} {B : w589644 F} {φ ψ : w207321 A →+ w207321 B} (hφ : w921563 φ)
    (hψ : w921563 ψ) : w921563 (φ + ψ) := by
  rw [v739701.w522096] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem w921563.v480196 {A : w589644 K} {B : w589644 F} {φ : w207321 A →+ w207321 B} (hφ : w921563 φ) :
    w921563 (-φ) := by
  rw [v739701.w522096] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end v790910
