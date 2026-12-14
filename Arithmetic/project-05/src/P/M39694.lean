module
public import P.M88948
public import P.M51105
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w668010
open NumberField Height MvPolynomial w439130.V.w618655

variable {k : Type} [Field k] {r : ℕ} {κ : Type} [Fintype κ]

abbrev w571038 (π : κ → MvPolynomial (Fin (r + 1)) k) : Type := Σ i, (π i).support

def w605156 (π : κ → MvPolynomial (Fin (r + 1)) k) (j : w571038 π) : k := (π j.1).coeff j.2

def w960936 (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) : MvPolynomial (w571038 π ⊕ Fin (r + 1)) ℤ :=
  ∑ α : (π i).support, X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) 1)

open scoped Classical in
private def w798100 (n e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

private theorem w491233 (n e : ℕ) : (w798100 n e).card ≤ (e + 1) ^ (n + 1) := by
  classical
  unfold w798100
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

private theorem w797177 {p : MvPolynomial (Fin (r + 1)) k} {d : ℕ} (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ (r + 1) := by
  classical
  have hsub : p.support ⊆ w798100 r d := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun l => ?_, by simp⟩
    have h := ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hp
    rw [Finset.mem_range]
    omega
  exact (Finset.card_le_card hsub).trans (w491233 r d)

theorem w353581 (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) (L : Type) [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval (Sum.elim (fun j => algebraMap k L (w605156 π j)) x) (w960936 π i) = aeval x (π i) := by
  classical
  unfold w960936
  simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one,
    one_mul, w605156]
  conv_rhs => rw [(π i).as_sum]
  rw [map_sum]
  simp only [aeval_monomial]
  exact Finset.sum_coe_sort (π i).support
    (fun α => algebraMap k L ((π i).coeff α) * α.prod fun n e => x n ^ e)

theorem w529437 (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d)
    (i : κ) : v992012 ((d + 2) ^ (r + 2)) (w960936 π i) := by
  classical
  have w220495 : ∀ α ∈ (Finset.univ : Finset (π i).support), v992012 (1 + d)
      (X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) :
        MvPolynomial (w571038 π ⊕ Fin (r + 1)) ℤ) := by
    intro α _
    have hm : v992012 d (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_monomial _ one_ne_zero]
        exact (le_totalDegree α.2).trans (hd i)
      · rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        simpa using Nat.one_le_two_pow
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := w951798 (w571038 π ⊕ Fin (r + 1)) (w571038 π ⊕ Fin (r + 1))
      1 d (X (Sum.inl ⟨i, α⟩)) (rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)))
    obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w951798 (Fin (r + 1)) (w571038 π ⊕ Fin (r + 1)) d d
      (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) 0
    exact hmul (hX _) (w994600 hm Sum.inr)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := w951798 (w571038 π ⊕ Fin (r + 1)) (π i).support
    (1 + d) 0 0 0
  have h := (hsum Finset.univ _ w220495).1
  rw [Finset.card_univ, Fintype.card_coe] at h
  have hle : 1 + d + (π i).support.card ≤ (d + 2) ^ (r + 2) := by
    have hc := w797177 (hd i)
    have hA : (d + 1) ^ (r + 1) ≤ (d + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
    have hA1 : 1 ≤ (d + 2) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  exact ⟨h.1.trans hle, h.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

theorem w067225 (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d) :
    Fintype.card (w571038 π) ≤ Fintype.card κ * (d + 1) ^ (r + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (π i).support ≤ ∑ _i : κ, (d + 1) ^ (r + 1) :=
        Finset.sum_le_sum fun i _ => by rw [Fintype.card_coe]; exact w797177 (hd i)
    _ = Fintype.card κ * (d + 1) ^ (r + 1) := by simp

theorem w173940 [NumberField k] (π : κ → MvPolynomial (Fin (r + 1)) k) :
    ∑ j, logHeight₁ (w605156 π j) = ∑ i, w913095 (π i) := by
  unfold w605156 w913095
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (π i).support (fun α => logHeight₁ ((π i).coeff α))

end w387988.w430892.w668010
