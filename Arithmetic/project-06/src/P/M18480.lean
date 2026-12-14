import P.M84283

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.v274497.w205963
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : v963597 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def w189712 (c : 𝓛.γ → k) : Matrix (v262029 𝓛 a ξ) (v262029 𝓛 a ξ) k :=
  fun δ δ' => w021680 c (v779970 𝓛 a ξ) (pderiv (.inr (.inr ((v842903 𝓛 a ξ).symm δ'))) (w215121 𝓛 a ξ δ))

omit [Field k] in
theorem w250388 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem w843931 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : w012267 c x (fun l => if l = n then 1 else 0) P = w021680 c x (pderiv (.inr n) P) := by
  simp [w012267]

theorem w621994 (m : Fin d) (u : w286111 𝓛) :
    aeval (v779970 𝓛 a ξ) (pderiv (.inr ((v842903 𝓛 a ξ).symm (.inl u))) (v724479 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have w713276 : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ w976230 𝓛 j)
    rw [w071937, pderiv_X, if_neg w713276]
    simp [Pi.single_apply]
  · rw [w455121 𝓛 a ξ ⟨m, h⟩, w149666]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem w010400 (m : Fin d) (ε : Unit ⊕ w689974 a ξ) :
    aeval (v779970 𝓛 a ξ) (pderiv (.inr ((v842903 𝓛 a ξ).symm (.inr ε))) (v724479 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [w071937, pderiv_X]
    simp [Pi.single_apply]
  · rw [w455121 𝓛 a ξ ⟨m, h⟩, w149666]
    simp [pderiv_X, Pi.single_apply]

theorem w694818 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : v262029 𝓛 a ξ) :
    w021680 c (v779970 𝓛 a ξ) (pderiv (.inr (.inr ((v842903 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, w021680 c a (pderiv (.inr m) P) *
        aeval (v779970 𝓛 a ξ) (pderiv (.inr ((v842903 𝓛 a ξ).symm δ)) (v724479 𝓛 a ξ m)) := by
  classical
  rw [← w843931, w718545]
  simp only [w250388]

theorem w461722 (c : 𝓛.γ → k) (u u' : w286111 𝓛) :
    w189712 (a := a) ξ c (.inl u) (.inl u') = w021680 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [w189712, w215121, w694818]
  simp only [w621994, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem w202763 (c : 𝓛.γ → k) (u : w286111 𝓛) (ε : Unit ⊕ w689974 a ξ) :
    w189712 (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [w189712, w215121, w694818]
  simp [w010400]

theorem w199626 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ w689974 a ξ) :
    w189712 (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [w189712, w215121, w149666, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [w189712, w215121, map_sub, map_sub, w694818]
    simp only [w010400, mul_zero, Finset.sum_const_zero, sub_zero, w149666, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem w947018 (c : 𝓛.γ → k) (hS : w960950 𝓛 c a) :
    (Matrix.of fun u u' : w286111 𝓛 => w021680 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, w869803⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun w869803 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [w021125, w164211, dif_neg u.2, mul_comm]

theorem w034253 (c : 𝓛.γ → k) (hS : w960950 𝓛 c a) : (w189712 (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (w189712 (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact w202763 ξ c u ε
  have w209487 : (w189712 (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, w199626, Matrix.one_apply]
  have w206190 : (w189712 (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : w286111 𝓛 => w021680 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact w461722 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (w189712 (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, w209487, Matrix.det_one, mul_one,
    w206190]
  exact w947018 c hS

theorem w205948 (c : 𝓛.γ → k) (i j : Fin (v301926 𝓛 a ξ)) :
    aeval (v779970 𝓛 a ξ) (pderiv (Sum.inr j : w067722 𝓛 a ξ) (subst c (w215121 𝓛 a ξ (v842903 𝓛 a ξ i)))) =
      w021680 c (v779970 𝓛 a ξ) (pderiv (.inr (.inr j)) (w215121 𝓛 a ξ (v842903 𝓛 a ξ i))) := by
  classical
  rw [w021125, w164211]

theorem w529305 (c : 𝓛.γ → k) (hS : w960950 𝓛 c a) :
    aeval (v779970 𝓛 a ξ) (w439130.V.v817492.v882934 fun j => subst c ((w213036 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [w439130.V.v817492.v882934, AlgHom.map_det]
  have hE : (aeval (v779970 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((w213036 𝓛 a ξ).ρ i))) =
      (w189712 (a := a) ξ c).submatrix (v842903 𝓛 a ξ) (v842903 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, w189712,
      Equiv.symm_apply_apply]
    exact w205948 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact w034253 ξ c hS

end w439130.v274497.w724930
