module
public import P.M51708

@[expose] public section

noncomputable section

namespace w439130.w642147.w451509.v861911

open MvPolynomial w439130.w642147 w439130.V.w618655

namespace w756325

theorem w910047 {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem w498248 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [w910047 (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    w910047 P (Finset.subset_union_left (s₂ := Q.support)),
    w910047 Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem w072093 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem w151237 {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem w586498 {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 s P) (hsg : s ≤ g) :
    v992012 g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem w903527 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem w705735 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (w518154 n T) := by
  intro b c h
  unfold w518154 at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem w439016 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (w206035 n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [w206035]
  | succ j => simp [w206035, totalDegree_X]

theorem w411454 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (w206035 n T a).support, ((w206035 n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [w206035]
  | succ j => simp only [w206035, Fin.cases_succ]; rw [w151237]

theorem w063128 {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    v992012 g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + w206035 n T p.2 : MvPolynomial (v209447 k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (w439016 n T p.2).trans (by omega)
  · have w462571 : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (w498248 _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (w498248 _ _) _) ?_
    rw [w072093, w151237, w151237]
    have := w411454 n T p.2
    omega

theorem w993249 (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (v209447 k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [v209447, w962807, w611984, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end w756325

open w756325 in
theorem w078205 : w756325 := by
  intro k n s g T E hE hsg hg
  refine ⟨w993249 k n T, fun i => ?_⟩
  rcases i with b | p
  · exact w903527 (w705735 n T) (w586498 (hE b.1) hsg)
  · exact w063128 T p hg

end w439130.w642147.w451509.v861911
