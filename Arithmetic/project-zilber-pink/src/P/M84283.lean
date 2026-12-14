import P.M51020

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.v274497.w205963
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : v963597 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem w932281 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem w961138 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    w012267 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [w012267, pderiv_X, Pi.single_apply]

theorem w718545 (c : 𝓛.γ → k) (w : w067722 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    w012267 c (v779970 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, w021680 c a (pderiv (.inr m) P) * ∑ l, aeval (v779970 𝓛 a ξ) (pderiv l (v724479 𝓛 a ξ m)) * w l := by
  classical
  have w573381 : (fun n => w021680 c (v779970 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (v724479 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [w276559]
    exact w607146 𝓛 a ξ c
  rw [lift, w235620, w573381, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, w605689, mul_zero, Finset.sum_const_zero, zero_add,
    w805932, w276559]

theorem w704896 {v : Matrix (Fin 𝓛.s) (Fin d) k} (w573381 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (v779970 𝓛 a ξ) (pderiv l (v724479 𝓛 a ξ m)) * v466447 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [w071937, w932281, w573381]
    rfl
  · rw [w455121 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, w149666, w932281, v466447, Sum.elim_inr,
      Equiv.apply_symm_apply, w343261]

theorem w335160 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    w021680 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, w276559, aeval_rename]
  rfl

theorem w296093 (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (w573381 : w397901 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : v262029 𝓛 a ξ) : w012267 c (v779970 𝓛 a ξ) (v466447 𝓛 a ξ v i) (w215121 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [w215121, w718545]
    simp only [w704896 ξ w573381.1]
    exact w573381.2 i u.1 u.2
  · rw [w215121, w234530, w897459, w149666, rename_X, w961138]
    simp [v466447, w343261]
  · rw [w215121, w234530, w718545, w149666, rename_X, w961138]
    simp only [w704896 ξ w573381.1, w335160]
    simp [v466447, w343261]

end w439130.v274497.w724930
