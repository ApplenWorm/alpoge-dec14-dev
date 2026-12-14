module
public import P.M09459
public import P.M23190
public import P.M66545
public import P.M11140

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655
open w439130.V.w214750.v126221 (subst w030355)
open Fintype (card)
open w720699 w548160
open w439130.V.w214750.v126221 (w163626.w552000)

namespace w382450

theorem w664252 {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem w243311 : w281190 := by
  intro σ _ _ r 𝓛 x V A w552858
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (v456095 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have w294159 : ∀ i, Sum.inl i ∈ Finset.univ.map (v456095 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [v456095]
  have w351038 : ∀ k, Sum.inr k ∉ Finset.univ.map (v456095 𝓛) := fun k => by simp [v456095]
  have w508654 : ∀ i, subst 𝓛.c (w215121 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    w664252 _ _ _
  have w891127 : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = w021680 𝓛.c y P := fun y P => by
    exact (w811663 (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v w674706 w573381 => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [w508654, aeval_rename]
      exact w552858.etale.1 i (by rwa [← w294159])
    · beta_reduce
      exact (w891127 x _).trans (w552858.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine w552858.etale.2 (v ∘ Sum.inl) (fun l hl => w674706 _ ((w294159 l).2 hl)) (fun i hi => ?_)
    have h := w573381 (.inl i) (by rwa [w294159])
    beta_reduce at h ⊢
    rw [w508654, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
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

end w382450
end w439130.V.v817492
