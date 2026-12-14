module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace w357961.w080701.w251255

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem w126424 : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem w992459 (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def v633096 (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem w242478 {s t : OnePoint K} : v633096 (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [v633096, sub_eq_zero]

theorem w054587 (r : K) (x y : Fin 2 → K) : v633096 (r • x) y = r * v633096 x y := by
  simp only [v633096, Pi.smul_apply, smul_eq_mul]; ring

theorem w176985 (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    v633096 (M *ᵥ x) (M *ᵥ y) = M.det * v633096 x y := by
  simp [v633096, det_fin_two]; ring

private theorem w280019 (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem w533535 (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (w280019 c)

variable [DecidableEq K]

private theorem w595649 (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (w280019 c) := by
  cases c <;> rfl

private theorem w801475 (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (w533535 γ c) := by
  rw [OnePoint.equivProjectivization_smul, w595649, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

theorem w722335 (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (w801475 γ c).symm.trans (w595649 (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => w533535 γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem w052869 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [w801475, w595649, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

theorem w590701 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : v633096 x y ≠ 0 := fun h => h₁ (w242478.1 h)
  set a := v633096 (rep u) y / v633096 x y; set b := v633096 x (rep u) / v633096 x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * v633096 x y by simp [M, det_fin_two, v633096]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (w242478.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (w242478.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [v633096] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, w052869 (r := a) ?_,
    w052869 (r := b) ?_, w052869 (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

theorem w528816 {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := w590701 h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := w590701 h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end w357961.w080701.w251255
