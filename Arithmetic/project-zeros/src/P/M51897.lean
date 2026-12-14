module
public import P.M75643
public import P.M81457
public import P.M64412
public import P.M13756
public import P.M22454

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w904492 w357961.w080701 w903466

section w738162

variable {K : Type} [Field K] {M : w322504.{0} K}

def w244730 (F G : K[X]) (δ n : ℕ) : Matrix (Fin (δ * (n - 1) + 1)) (Fin n) K :=
  fun k i => (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k

def w939071 (F G : K[X]) (δ : ℕ) (a : w889322 M) : w889322 M := fun e =>
  ⨆ (n : ℕ) (u : K[X]) (_ : u.natDegree + (δ * (n - 1) + 1) ≤ e),
    ((a n).map (w244730 F G δ n)).map (w165934 u (δ * (n - 1) + 1) e)

theorem w753617 (F G : K[X]) (δ : ℕ) (a : w889322 M) : (w939071 F G δ a).v813164 := by
  intro α β e
  simp only [w939071, w322504.v818941]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
  have hu' : ((C α * X + C β) * u).natDegree + (δ * (n - 1) + 1) ≤ e + 1 := by
    have h1 : ((C α * X + C β) * u).natDegree ≤ (C α * X + C β).natDegree + u.natDegree :=
      natDegree_mul_le
    have h2 : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    omega
  refine le_iSup_of_le n (le_iSup_of_le ((C α * X + C β) * u) (le_iSup_of_le hu' ?_))
  rw [v747052.Sub.v708928, w904492.w132857, w904492.w042289.w250377 _ hu]

def w374343 (F G : K[X]) (δ : ℕ) (𝔟 : w657597 M) : w657597 M := w657597.gen _ (w753617 F G δ 𝔟.b)

end w738162

end w920300.w209100
