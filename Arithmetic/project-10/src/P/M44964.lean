module
public import P.M24239
public import P.M96580

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem w522328 {Φ : ℍ → ℂ} {M N h : ℕ} (hh : 0 < h) (hMN : M ∣ N)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, w822730 Φ γ τ = w822730 Φ γ τ') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (ρ : Equiv.Perm (Fin h)) (δ : Fin h → SL(2, ℤ))
    (hδ : ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (h : ℤ)]) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      ∑ i ∈ Finset.range h, Φ (w598550 h i (γ • τ)) - ∑ i ∈ Finset.range h, Φ (w598550 h i τ) =
        h * w822730 Φ γ τ + w822730 Φ g τ := by
  have w032021 : Gamma1 N ≤ Gamma1 M := w150612 hMN
  have w782111 : Gamma0 N ≤ Gamma0 M := w280491 hMN
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin h)), δ i * γ⁻¹ ∈ Gamma1 M := fun i _ => w032021 (hδ i).1
  obtain ⟨g, w998494, w741465⟩ :=
    w889193 (Gamma1_in_Gamma0 M) hΦ Finset.univ (fun i => δ i * γ⁻¹) hg
  refine ⟨g, w998494, fun τ => ?_⟩
  have key : ∀ i : Fin h, Φ (w598550 h i (γ • τ)) =
      Φ (w598550 h (ρ i) τ) + w822730 Φ (δ i * γ⁻¹) τ + w822730 Φ γ τ := by
    intro i
    have hgi : δ i * γ⁻¹ ∈ Gamma0 M := Gamma1_in_Gamma0 M (hg i (Finset.mem_univ i))
    rw [w639298 hh (hδ i).2 τ]
    have h1 := w214587 hΦ hgi γ (w598550 h (ρ i) τ)
    rw [inv_mul_cancel_right, hΦ _ hgi (w598550 h (ρ i) τ) τ,
      hΦ _ (w782111 hγ) (w598550 h (ρ i) τ) τ] at h1
    simp only [w822730] at h1 ⊢
    linear_combination h1
  have hsum : ∑ i ∈ Finset.range h, Φ (w598550 h i (γ • τ)) =
      ∑ i : Fin h, Φ (w598550 h i (γ • τ)) :=
    (Fin.sum_univ_eq_sum_range (fun i => Φ (w598550 h i (γ • τ))) h).symm
  have hsum' : ∑ i ∈ Finset.range h, Φ (w598550 h i τ) = ∑ i : Fin h, Φ (w598550 h (ρ i) τ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (w598550 h i τ)) h]
    exact (Equiv.sum_comp ρ (fun i : Fin h => Φ (w598550 h i τ))).symm
  rw [hsum, hsum', w741465 τ]
  simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end w387988
