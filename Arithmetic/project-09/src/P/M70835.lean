module
public import P.M51105

@[expose] public section

namespace w439130.w056610.w659653

open MvPolynomial w439130.V.w618655

private theorem w775949 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : v992012 e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [mem_support_iff, not_not] at hs
    simp [hs]

private theorem w569485 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : v992012 e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast w775949 hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem w988879 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : v992012 e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hH.1)

theorem w603358 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact w569485 hH _
  · intro H hH H' w837062 w331155
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => w988879 hH h i) fun h => w988879 w837062 h i)
      have h := congrFun w331155 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, mem_support_iff, mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

theorem w387994 {σ : Type} (p : MvPolynomial σ ℤ) : ∃ g, v992012 g p := by
  refine ⟨p.totalDegree + ∑ a ∈ p.support, (p.coeff a).natAbs, Nat.le_add_right _ _, ?_⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le

end w439130.w056610.w659653
