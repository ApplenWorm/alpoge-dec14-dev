module
public import P.M57040

@[expose] public section

namespace w439130.w611278.v281166

open MvPolynomial

variable {g M : ℕ}

theorem v992012.mono {s s' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : s ≤ s') (hP : v992012 s P) :
    v992012 s' P := by
  exact ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem v992012.w231760 {s : ℕ} {σ τ : Type} (e : σ ≃ τ) {P : MvPolynomial σ ℤ} (hP : v992012 s P) :
    v992012 s (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective e.injective hab]
  simp only [coeff_rename_mapDomain _ e.injective]
  exact hP.2

theorem v992012.v705159 {s : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hP : v992012 s P)
    (w : σ → ℕ) (j : ℕ) : v992012 s (weightedHomogeneousComponent w j P) := by
  have hsub : (MvPolynomial.weightedHomogeneousComponent w j P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    rw [mem_support_iff]
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  refine (Finset.sum_le_sum_of_subset hsub).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

theorem w371575.mono {s s' : ℕ} {ι D : Type} {H : Set D} {F : ι → D → ℂ} (h : s ≤ s') (hF : w371575 s H F) :
    w371575 s' H F := by
  obtain ⟨P, hP0, hPb, w403388⟩ := hF
  exact ⟨P, hP0, hPb.mono h, w403388⟩

theorem w681483.mono {s s' k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : s ≤ s') (hu : w681483 s M k u) :
    w681483 s' M k u := by
  exact fun f => (hu f).mono h

theorem w764859.mono {C C' : ℕ} (h : C ≤ C') (hC : w764859 g M C) : w764859 g M C' := by
  intro d F hF w307406
  refine hC d F hF fun Γ G hG hΓ m hm => w307406 Γ G hG hΓ m (hm.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

end w439130.w611278.v281166
