module
public import P.M50782
public import P.M99368
public import P.M25666
public import P.M73365

@[expose] public section

namespace w387988

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem w603236 (h : w670075) : w039463 := by
  intro A ι _ _ n N f hn w354342 hinv
  classical
  let S := w453279 A hn
  have w296595 : ∀ a, f a ∈ S := fun a => by
    obtain ⟨β, hβ, he⟩ := w354342 a
    exact w982003 hβ he
  let E := Finset.univ.filter fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a
  let Q : MvPolynomial (Option ι) S := ∏ e ∈ E, (MvPolynomial.X none -
    ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a), w296595 (e a)⟩ : S))
  let ev : ℍ → (S →+* ℂ) := fun τ => (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp S.subtype
  have hQ : ∀ τ, MvPolynomial.map (ev τ) Q = ∏ e ∈ E, (MvPolynomial.X none -
      ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) := by
    intro τ
    simp only [Q, map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have hcoeff : ∀ m τ, ((Q.coeff m : S) : ℍ → ℂ) τ = (MvPolynomial.map (ev τ) Q).coeff m := by
    intro m τ
    rw [MvPolynomial.coeff_map]
    rfl
  have w831171 : ∀ m (g : SL(2, ℤ)) τ, ((Q.coeff m : S) : ℍ → ℂ) (g • τ) =
      ((Q.coeff m : S) : ℍ → ℂ) τ := by
    intro m g τ
    rw [hcoeff, hcoeff, hQ, hQ]
    exact congrArg (fun R => R.coeff m) (w274808 f hinv g τ)
  have hP : ∀ m, ∃ P : Polynomial A, ∀ τ,
      ((Q.coeff m : S) : ℍ → ℂ) τ = Polynomial.eval₂ A.subtype (w949631 τ) P := by
    intro m
    obtain ⟨K, β, hβ, hs⟩ := (Q.coeff m).2
    obtain ⟨P, -, -, w261715⟩ := h A ⊤ n K (fun k => ⟨β k, hβ k⟩) _ hn (w831171 m)
      (fun _ => Submodule.mem_top) hs
    exact ⟨P, fun τ => (w261715 τ).trans (Polynomial.aeval_def _ _)⟩
  choose P hP using hP
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (P m), fun τ => ?_⟩
  rw [← hQ τ]
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hm
  · exact hP m τ
  · rw [not_not] at hm
    rw [hm, map_zero, map_zero]

end w387988
