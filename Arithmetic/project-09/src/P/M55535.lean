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
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [v633096, sub_eq_zero]

theorem w054587 (r : K) (x y : Fin 2 → K) : v633096 (r • x) y = r * v633096 x y := by
  simp only [v633096, Pi.smul_apply, smul_eq_mul]
  ring

theorem w176985 (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    v633096 (M *ᵥ x) (M *ᵥ y) = M.det * v633096 x y := by
  simp only [v633096, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem w722335 (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem w052869 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := w722335 γ c
  have hw : v633096 (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, w054587]
    simp [v633096, mul_comm]
  rw [w054587] at hw
  exact w242478.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem w590701 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : v633096 (rep s) (rep t) ≠ 0 := fun h => h₁ (w242478.1 h)
  have ha : v633096 (rep u) (rep t) ≠ 0 := fun h => h₃ (w242478.1 h).symm
  have hb : v633096 (rep s) (rep u) ≠ 0 := fun h => h₂ (w242478.1 h)
  set a := v633096 (rep u) (rep t) with ha'
  set b := v633096 (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have w557112 : M.det ≠ 0 := by
    have : M.det = a * b * v633096 (rep s) (rep t) := by
      simp only [M, det_fin_two_of, v633096]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M w557112, w052869 (r := a) ?_,
    w052869 (r := b) ?_, w052869 (r := v633096 (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', v633096] <;> ring

theorem w528816 {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := w590701 h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := w590701 h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end w357961.w080701.w251255
