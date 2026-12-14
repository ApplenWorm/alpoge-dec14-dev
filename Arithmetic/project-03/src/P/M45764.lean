module
public import P.M92482

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w439130.w056416

def w398124.v419109 (g M : ℕ) : w398124 g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  w987717 := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  w340695 := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  w132652 := Equiv.refl _
  exponent := fun _ => 0
  w118836 := 0
  w270132 := 0
  w261735 := fun _ _ h => h
  w610866 := fun _ _ h => h
  w334906 := fun _ _ _ => by simp
  w944563 := fun _ _ _ => by simp
  w775861 := fun _ => by simp

theorem w398124.w474190 {M : ℕ} (Γ : w398124 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : w137641 (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := w959643 hτ 1
  have h : w137641 (w144437 (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.w987717 x, hx] at h

def w398124.comp {M : ℕ} (Γ₂ Γ₁ : w398124 g M) : w398124 g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  w987717 := fun x => by
    have h : w144437 (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (w144437 (Γ₁.map x.1)) :=
      Γ₂.w987717 ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.w987717 x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (w144437 (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.w987717 x, mul_assoc]
  w340695 := fun τ hτ => mul_ne_zero (Γ₁.w340695 τ hτ) (Γ₂.w340695 _ (Γ₁.w474190 hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  w132652 := Γ₁.w132652.trans Γ₂.w132652
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  w118836 := Γ₁.w118836 + Γ₂.w118836
  w270132 := Γ₁.w270132 + Γ₂.w270132
  w261735 := fun a s h => Γ₂.w261735 _ _ (Γ₁.w261735 a s h)
  w610866 := fun a b h => Γ₂.w610866 _ _ (Γ₁.w610866 a b h)
  w334906 := fun τ hτ a => by
    rw [Γ₁.w334906 τ hτ a, Γ₂.w334906 _ (Γ₁.w474190 hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  w944563 := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.w944563 τ hτ E, Γ₂.w944563 _ (Γ₁.w474190 hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  w775861 := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((w144373 g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((w144373 g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (w594081 g → ℂ) →ₗ[ℂ] w594081 g → ℂ) =
        w794249 M ^ Γ₂.w118836 * Γ₂.factor (w144437 (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.w775861 ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.w775861 x,
      Γ₁.w987717 x]
    simp only [pow_add, mul_pow]
    ring

theorem w398124.w986266 (g M : ℕ) : (w398124.v419109 g M).act = fun τ => τ := rfl

theorem w398124.w368680 {M : ℕ} (Γ₂ Γ₁ : w398124 g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end w439130.w611278
