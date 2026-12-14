import P.M44110

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w516301
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w235257 : w715684 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w018676, w262288, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, w546358, hAnd, -, -, -, -, w837422, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T w713276 hβ hT w378092
  have w393929 := w837422 S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine w546358 S _ _ _ _ (hAnd S m (2 * T) _ _ h w393929) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' w745764
    obtain ⟨E, hE, rfl⟩ := w262288 ((P : ℕ) ^ n) Z E' p α γ β χ w713276 hu w745764
    show dist (A.w420401 P y) (S.ζ P _ a) ≤ e
    rw [(S.w870895 P hP).w381272 E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) w713276 hu hE.1 w378092]
    exact h1 E hE
  · intro h
    refine w546358 S _ _ _ _ (hAnd S m (2 * T) _ _ h w393929) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.w420401 P y) (S.ζ P _ a) ≤ e := h1 _ (w018676 ((P : ℕ) ^ n) Z E p α γ β χ hE w713276 hu)
    rwa [(S.w870895 P hP).w381272 E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) w713276 hu hE.1 w378092] at h2

theorem w236195 : w954982 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w725063, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, w546358, hAnd, -, -, -, -, w837422, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have w393929 := w837422 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine w546358 S _ _ _ _ (hAnd S m (2 * T) _ _ h w393929) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' w745764
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
      ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := w725063 ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ w745764 hsurj hcomp
  have w214820 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E'
        α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [w214820] at h2
  show dist (A.w420401 P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE

end w439130.E.v208099.w727035.w516301
