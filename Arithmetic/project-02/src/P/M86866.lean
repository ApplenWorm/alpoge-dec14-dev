import P.M03148

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {g k d : ℕ}

def w943695 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (μ : ℂ) (k : ℕ) (y : ℂ⸨X⸩) (j : Fin k) : ℂ :=
  μ ^ k * (Φ y).coeff (-((j : ℕ) : ℤ))

theorem w825002 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  rw [← w509540, map_mul, AlgEquiv.commutes, w509540]

def w752135 {C C' : w569116 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.v463352 C' μ Φ) : C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

theorem w128875 (cl : w325526) {C C' : w569116 ℂ g} (hC' : C'.v225906) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h : C.v463352 C' μ Φ) {φ : C.ring} (hφ : w371391 k φ.1) : ∃ φ' : C'.ring,
      φ'.1 = shift C' k (w943695 Φ μ k φ.1) ∧ w752135 h φ = (μ : ℂ)⁻¹ ^ k • φ' := by
  refine ⟨(μ : ℂ) ^ k • w752135 h φ, ?_,
    by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul]⟩
  have w573381 : ((μ : ℂ) ^ k • w752135 h φ : C'.ring).1 = (μ : ℂ) ^ k • Φ φ.1 := v419449 _ _
  obtain ⟨h₁, h₂⟩ := h.1 (-k) φ.1 hφ.2
  have h₃ := (cl g ℂ C' hC').2.1 _ ((μ : ℂ) ^ k • w752135 h φ).2 k (w573381 ▸ w523920.smul _ h₁)
  rw [h₃, w573381, Finset.sum_range_succ, Finset.sum_range, add_comm, HahnSeries.coeff_smul, h₂, hφ.1]
  simp [shift, w943695]

theorem w482479 {C C' : w569116 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.v463352 C' μ Φ) :
    IsIntegrallyClosed C.ring ↔ IsIntegrallyClosed C'.ring := by
  have e := (w752135 h).toRingEquiv
  exact ⟨fun _ => .of_equiv e, fun _ => .of_equiv e.symm⟩

theorem w867960.w332440 (cl : w325526) (sc : w924271) {C C' : w569116 ℂ g} (hC : C.v225906) (hC' : C'.v225906)
    {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.v463352 C' μ Φ) (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ}
    {a' : Fin (k + 1) → ℂ} {u : w209440 k d} (hu : w867960 C' (w943695 Φ μ k (shift C k a))
      (w943695 Φ μ (k + 1) (shift C (k + 1) a')) u) : w867960 C a a' (u.v563462 (μ : ℂ)⁻¹) := by
  intro φ f hφ hf
  have w584886 : w371391 k φ.1 := hφ ▸ (cl.w083346 hC hg a).elim fun _ h => h.1 ▸ h.2
  have hfm : w371391 (k + 1) f.1 := hf ▸ (cl.w083346 hC (hg.trans k.le_succ) a').elim fun _ h => h.1 ▸ h.2
  obtain ⟨φ', hφ', w607904⟩ := w128875 cl hC' h w584886
  obtain ⟨f', hf', w160708⟩ := w128875 cl hC' h hfm
  exact (sc k d _ u (inv_ne_zero μ.ne_zero) hk).2.2 _ _ (w752135 h) φ f φ' f' w584886 hfm w607904 w160708
    (hu φ' f' (hφ ▸ hφ') (hf ▸ hf'))

theorem w485436 {O : Set ℂ} {C : ℂ → w569116 ℂ g} {Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} {μ : ℂ → ℂ}
    (hΦ : ∀ j l, ContinuousOn (fun s => (Φ s ((C s).f j)).coeff l) O) (hμ : ContinuousOn μ O) (a : Fin k → ℂ)
    (j : Fin k) : ContinuousOn (fun s => w943695 (Φ s) (μ s) k (shift (C s) k a) j) O := by
  simp only [w943695, shift, map_add, map_sum, w825002, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  exact (hμ.pow k).mul ((hΦ _ _).add (continuousOn_finsetSum _ fun i _ => (hΦ i _).const_smul (a i)))

end w439130.w705092.w742786
