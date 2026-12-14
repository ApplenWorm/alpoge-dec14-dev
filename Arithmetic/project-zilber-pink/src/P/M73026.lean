import P.M63483

noncomputable section
namespace w439130.v274497
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655
open w439130.V.w214750.v126221 (subst)

section w942651
variable {k : Type} [Field k] {d : ℕ} (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def w910262 : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else w021680 c a (pderiv (.inr l) (𝓛.R i))

theorem w164211 (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = w021680 c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, w021680]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [w021680]

theorem w021125 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem w349370 (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = w021680 c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [w021125, w164211]

theorem w835697 (h : w960950 𝓛 c a) :
    Function.Injective (w910262 𝓛 c a).mulVecLin := by
  unfold w960950 w991101 at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, w910262, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, w910262, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w349370, mul_comm]

end w942651

theorem w720224 : w116457 := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (w835697 𝓛 c a h)
  choose v w573381 using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (w573381 i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, w910262, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have w713276 : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (w573381 b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, w910262, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, w713276]

end w439130.v274497
