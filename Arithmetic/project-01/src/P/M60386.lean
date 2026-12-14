import P.M58243
import P.M19351

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.w214750.v126221 (subst)
open w439130.V.v817492.w382450 (w664252)
open w439130.v274497 (w588642)

private theorem w002576 {γ ι F : Type} [Field F] (c : γ → F) (y : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval y (subst c P) = w021680 c y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, w021680]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    simp only [subst, map_mul, aeval_X, hp]
    rcases k with k | k <;> simp [w021680]

theorem w243311 : w281190 := by
  intro F _ _ σ _ _ r 𝓛 c₀ x V A w552858
  classical
  have w294159 : ∀ i, Sum.inl i ∈ Finset.univ.map (v456095 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [v456095]
  have w351038 : ∀ k, Sum.inr k ∉ Finset.univ.map (v456095 𝓛) := fun k => by simp [v456095]
  have w508654 : ∀ i, subst c₀ (w215121 𝓛 (.inl i)) = rename Sum.inl (subst c₀ (𝓛.R i)) := fun i =>
    w664252 _ _ _
  refine ⟨?_, fun v w674706 w573381 => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [w508654, aeval_rename]
      exact w552858.etale.1 i (by rwa [← w294159])
    · beta_reduce
      exact (w002576 c₀ x _).trans (w552858.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine w552858.etale.2 (v ∘ Sum.inl) (fun l hl => w674706 _ ((w294159 l).2 hl)) (fun i hi => ?_)
    have h := w573381 (.inl i) (by rwa [w294159])
    beta_reduce at h ⊢
    rw [w508654, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst c₀ (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := w552858.w746881
      rw [v882934, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := w573381 (.inr j) (w351038 j)
    beta_reduce at h
    rw [Fintype.sum_sum_type] at h
    simp only [show ∀ l, v (.inl l) = 0 from fun l => congrFun hl l, zero_mul, Finset.sum_const_zero,
      zero_add] at h
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact congrFun hl l
  · exact congrFun hr l

end w439130.v262029.v819083.w964330
