module
public import P.M78551
public import P.M43155
public import P.M29212
public import P.M91905
public import P.M76427
public import P.M37124
public import P.M56969
public import P.M42481
public import P.M73662
public import P.M32463

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def w604544 (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ) (Z : PowerSeries ℂ) :
    PowerSeries ℂ :=
  match k with
  | 0 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ *
      PowerSeries.map (Int.castRingHom ℂ) e₆ * Z)
  | 1 => PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ ^ 2 * Z ^ 2
  | 2 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₆ * Z ^ 3)

private noncomputable def w444290 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) :
    PowerSeries ℂ :=
  PowerSeries.C (12 * (p : ℂ)) * w265690 p v

private theorem w127545 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : w166815 p A f φ) (hfg : ∀ τ, f τ = g τ) : w166815 p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem w612337 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : w166815 p A f φ) : w166815 p A (fun τ => -f τ) (-φ) := by
  refine w127545 ?_ fun τ => neg_one_mul (f τ)
  have h1 := h.v305283 (-1)
  rwa [map_neg, map_one, neg_one_mul] at h1

private theorem w491213 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (w573381 : v ≠ 0) :
    w166815 p 0 (fun τ => 12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹ * w102959 p v τ)
      (w444290 p v) := by
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have h := (w712802 p v w573381).v305283 (12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹)
  convert h using 1
  rw [w444290, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hπ]

private theorem w120902 (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p)
    (w573381 : v ≠ 0) (e₄ e₆ d : PowerSeries ℤ)
    (h₄ : w166815 p 0 (fun τ => ModularForm.E₄ τ) (PowerSeries.map (Int.castRingHom ℂ) e₄))
    (h₆ : w166815 p 0 (fun τ => ModularForm.E₆ τ) (PowerSeries.map (Int.castRingHom ℂ) e₆))
    (hd : w166815 p p (fun τ => (ModularForm.discriminant τ)⁻¹)
      (PowerSeries.map (Int.castRingHom ℂ) d)) :
    w166815 p p (fun τ => (w258430 k p : ℂ) * w709496 k p v τ)
      (w604544 k e₄ e₆ d (w444290 p v)) := by
  have hp : 0 < p := (w571196 p).pos
  have w512847 := w491213 p v w573381
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  match k with
  | 0 =>
    refine w127545 (w612337 (((hd.mul hp h₄).mul hp h₆).mul hp w512847)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [w258430, w709496, w190058, w491752, w717956]
    push_cast
    norm_num
    field_simp
    ring
  | 1 =>
    refine w127545 ((hd.mul hp (h₄.pow hp 2)).mul hp (w512847.pow hp 2)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [w258430, w709496, w190058, w717956]
    push_cast
    norm_num
    field_simp
    ring
  | 2 =>
    refine w127545 (w612337 ((hd.mul hp h₆).mul hp (w512847.pow hp 3))) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [w258430, w709496, w491752, w717956]
    push_cast
    norm_num
    field_simp
    ring

private theorem w080098 {S : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ S := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n ψ).2
  · intro h
    exact ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private theorem w057661 (k : Fin 3) (p : ℕ) [Fact (1 < p)] (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) (w512847 : ∀ n, PowerSeries.coeff n Z ∈ w012249 p) (n : ℕ) :
    PowerSeries.coeff n (w604544 k e₄ e₆ d Z) ∈ w012249 p := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) e ∈
      (PowerSeries.map (w012249 p).subtype).range := fun e =>
    w080098.2 fun m => by
      rw [PowerSeries.coeff_map, eq_intCast]
      exact intCast_mem _ _
  have hZ' := w080098.2 w512847
  revert n
  rw [← w080098]
  match k with
  | 0 => exact neg_mem (mul_mem (mul_mem (mul_mem (hi d) (hi e₄)) (hi e₆)) hZ')
  | 1 => exact mul_mem (mul_mem (hi d) (pow_mem (hi e₄) 2)) (pow_mem hZ' 2)
  | 2 => exact neg_mem (mul_mem (mul_mem (hi d) (hi e₆)) (pow_mem hZ' 3))

private theorem w761249 (σ : ℂ ≃+* ℂ) (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (w604544 k e₄ e₆ d Z) =
      w604544 k e₄ e₆ d (PowerSeries.map (σ : ℂ →+* ℂ) Z) := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.map (Int.castRingHom ℂ) e) = PowerSeries.map (Int.castRingHom ℂ) e :=
    fun e => by ext n; simp [PowerSeries.coeff_map]
  match k with
  | 0 => simp only [w604544, map_neg, map_mul, hi]
  | 1 => simp only [w604544, map_mul, map_pow, hi]
  | 2 => simp only [w604544, map_neg, map_mul, map_pow, hi]

private theorem w831715 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p)
    (σ : ℂ ≃+* ℂ) (hσ : σ (w996617 p) = w996617 p ^ s.val) :
    PowerSeries.map (σ : ℂ →+* ℂ) (w444290 p v) = w444290 p ![s * v 0, v 1] := by
  have hζ : w996617 p ^ p = 1 := by
    rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hw : σ ((w996617 p ^ (v 0).val)⁻¹) = (w996617 p ^ (s * v 0).val)⁻¹ := by
    rw [map_inv₀, map_pow, hσ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
  rw [w444290, w444290, map_mul, PowerSeries.map_C, w265690, w265690,
    w013009, hw]
  simp only [map_mul, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem w880639 : w032589 := by
  intro k p _ v w573381
  have hp : 0 < p := (w571196 p).pos
  obtain ⟨e₄, h₄⟩ := w567237 p hp
  obtain ⟨e₆, h₆⟩ := w748881 p hp
  obtain ⟨d, -, hd⟩ := w131095 p hp
  have h := w120902 k p v w573381 e₄ e₆ d h₄ h₆ hd
  refine ⟨fun n => PowerSeries.coeff n (w604544 k e₄ e₆ d (w444290 p v)),
    w057661 k p e₄ e₆ d _ (fun n => ?_), h.w634477 hp, fun τ => h τ⟩
  rw [w444290, PowerSeries.coeff_C_mul]
  exact w485018 p v w573381 n

theorem w012736 : w673922 := by
  intro k p _ v s σ β β' w573381 hs hσ hβ hβ' n
  have hp : 0 < p := (w571196 p).pos
  obtain ⟨e₄, h₄⟩ := w567237 p hp
  obtain ⟨e₆, h₆⟩ := w748881 p hp
  obtain ⟨d, -, hd⟩ := w131095 p hp
  have hv' : ![s * v 0, v 1] ≠ 0 := by
    intro h
    have h0 : s * v 0 = 0 := by simpa using congrFun h 0
    have h1 : v 1 = 0 := by simpa using congrFun h 1
    have w918091 : v 0 = 0 := by
      simpa using (hs.mul_right_eq_zero).1 h0
    exact w573381 (funext fun i => by fin_cases i <;> simp [w918091, h1])
  have toQ : ∀ (f : ℍ → ℂ) (γ : ℕ → ℂ), w935909 p p f γ →
      w166815 p p f (PowerSeries.mk γ) := fun f γ h τ => by
    simpa only [PowerSeries.coeff_mk] using h.2 τ
  have e₁ := w166815.v633342 hp (toQ _ _ hβ) (w120902 k p v w573381 e₄ e₆ d h₄ h₆ hd)
  have e₂ := w166815.v633342 hp (toQ _ _ hβ') (w120902 k p _ hv' e₄ e₆ d h₄ h₆ hd)
  have c₁ := congrArg (PowerSeries.coeff n) e₁
  have c₂ := congrArg (PowerSeries.coeff n) e₂
  rw [PowerSeries.coeff_mk] at c₁ c₂
  rw [c₁, c₂, ← w831715 p v s σ hσ, ← w761249, PowerSeries.coeff_map]
  rfl

end w387988.v752461
