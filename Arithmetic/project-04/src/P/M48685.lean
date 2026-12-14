module
public import P.M91011
public import P.M51105

@[expose] public section

noncomputable section
namespace w439130.w056610.w752253
open w351061 MvPolynomial w439130.V.w618655

def w180996 (M : ℕ) : Fin 2 × Fin (M + 1) × Fin (M + 1) ≃ Fin (2 * (M + 1) ^ 2) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

def w531806 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) : P.K :=
  ((((w180996 P.M).symm l).1 : ℕ) : P.K) +
    P.x ((w180996 P.M).symm l).2.2 / P.x ((w180996 P.M).symm l).2.1

private theorem w498248 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs
      ≤ ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)
    _ = ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero]]

private theorem w151237 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  simp [support_X]

private theorem w721313 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    v992012 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [w151237]; exact Nat.one_le_two_pow⟩

private theorem w547962 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i j : σ) :
    v992012 g (X i + X j : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans ?_, (w498248 _ _).trans ?_⟩
  · rw [totalDegree_X, totalDegree_X, max_self]; exact hg
  · rw [w151237, w151237]
    calc 1 + 1 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

theorem w233027 (P : Pair) (b i : Fin (P.M + 1)) :
    w531806 P (w180996 P.M (0, b, i)) = P.x i / P.x b := by
  simp [w531806]

theorem w474958 (P : Pair) (b i : Fin (P.M + 1)) :
    w531806 P (w180996 P.M (1, b, i)) = 1 + P.x i / P.x b := by
  simp [w531806]

theorem w823826 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) :
    w913216 (2 * (P.M + 1) ^ 2) P.x (w531806 P l) := by
  have hg : 1 ≤ 2 * (P.M + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨⟨e, b, i⟩, rfl⟩ := (w180996 P.M).surjective l
  have hb : aeval P.x (X b : MvPolynomial (Fin (P.M + 1)) ℤ) ≠ 0 := by rw [aeval_X]; exact P.x_ne b
  rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨X i, X b, w721313 hg i, w721313 hg b, hb, ?_⟩
    rw [w233027, aeval_X, aeval_X, mul_div_cancel₀ _ (P.x_ne b)]
  · refine ⟨X b + X i, X b, w547962 hg b i, w721313 hg b, hb, ?_⟩
    rw [w474958, map_add, aeval_X, aeval_X, mul_add, mul_one, mul_div_cancel₀ _ (P.x_ne b)]

end w439130.w056610.w752253
