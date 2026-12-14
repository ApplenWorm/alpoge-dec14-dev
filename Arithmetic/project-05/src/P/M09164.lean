module

public import P.M62262

@[expose] public section

noncomputable section

namespace w387988.w206840

open MvPolynomial w804548 w351061 w439130.V.w618655

variable {F : Type} [Field F] [NumberField F]

private theorem w131585 (g : ℕ) (e : Fin 2) :
    w602223 (g + 1) (X e : MvPolynomial (Fin 2) F) := by
  refine ⟨by rw [totalDegree_X]; omega, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp only [w658758, w158926] <;> positivity

private theorem w414158 {G : ℕ → ℕ} (hG : w767388 G) (hC : w068268 G) {g d : ℕ}
    {f : w804548 F d} (hf : w163568 g f) (j : ℕ) (e : Fin 2) :
    w602223 (G^[j] (g + 1)) (f.w014778 j e) := by
  induction j generalizing e with
  | zero => exact w131585 g e
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ F _ _ ((hf.2 e).mono ((Nat.le_succ g).trans (hG.w016201 j _))) ih

private theorem w037558 {s g : ℕ} {A B : MvPolynomial (Fin 2) F} {β : F}
    (hA : w602223 s A) (hB : w602223 s B) (hβ : ht β ≤ g) :
    w602223 (2 * s + g + 1) (A - C β * B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (hA.1.trans (by omega)) ?_), fun m => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hB.1.trans (by omega)
  · rw [coeff_sub, coeff_C_mul]
    have h₁ := w727055 (A.coeff m) (β * B.coeff m)
    have h₂ := w748277 β (B.coeff m)
    have h₃ := hA.2 m
    have h₄ := hB.2 m
    have h₅ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    push_cast
    linarith

theorem w363827 : w228631 := by
  intro G G' w513829 hD hC g F _ _ d f β i hf hβ hi
  have hG := w513829.1
  have w723954 : G^[99] (G^[i] (g + 1)) ≤ G' g := by
    refine (hG.w230601 (x := fun j => G^[j] (g + 1)) ?_ ?_ fun j _ => ?_).trans (w513829.2 g)
    · exact hi.trans (hG.w016201 97 g)
    · have := hG.w877084 99 g
      simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_succ_apply']
      exact hG.w324033 (i := 1) (j := 99) (by norm_num) le_rfl
  have hsize : 2 * G^[i] (g + 1) + g + 1 ≤ G' g := by
    have h₁ : G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[1] (G^[i] (g + 1)) :=
      hG.v707039 (i := 0) le_rfl le_rfl
    have h₂ : G^[i] (g + 1) + G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[2] (G^[i] (g + 1)) :=
      hG.v707039 h₁ (hG.w016201 1 _)
    have h₃ := hG.w016201 i (g + 1)
    have h₄ := hG.w324033 (i := 2) (j := 99) (b := G^[i] (g + 1)) (by norm_num) le_rfl
    omega
  have hA := w414158 hG hC hf i
  refine ⟨(hD _ _ F _ (f.w749813 β i)
    (w037558 (hA 0) (hA 1) hβ)).mono hsize,
    (hD _ _ F _ (w151026 f i 1) (hA 1)).mono ?_⟩
  have := hG.w016201 99 (G^[i] (g + 1))
  omega

end w387988.w206840
