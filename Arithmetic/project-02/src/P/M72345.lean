import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

namespace w465438

variable {M σ : Type} [Field M] (v : Valuation M ℝ≥0) (m : (σ →₀ ℕ) → ℝ≥0)

def top (P : MvPolynomial σ M) : ℝ≥0 := P.support.sup fun α => v (P.coeff α) * m α

theorem v581318 (P : MvPolynomial σ M) (α : σ →₀ ℕ) : v (P.coeff α) * m α ≤ top v m P := by
  by_cases h : α ∈ P.support
  · exact Finset.le_sup (f := fun α => v (P.coeff α) * m α) h
  · simp [MvPolynomial.notMem_support_iff.1 h]

theorem w641148 {P : MvPolynomial σ M} (h : top v m P ≠ 0) :
    ∃ A : Finset (σ →₀ ℕ), A.Nonempty ∧ ∀ α, α ∈ A ↔ v (P.coeff α) * m α = top v m P := by
  obtain ⟨a, ha, e⟩ := P.support.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => h (by simp [top, e]))
    fun α => v (P.coeff α) * m α
  refine ⟨P.support.filter fun α => v (P.coeff α) * m α = top v m P, ⟨a, Finset.mem_filter.2 ⟨ha, e.symm⟩⟩,
    fun α => Finset.mem_filter.trans (and_iff_right_of_imp fun e => MvPolynomial.mem_support_iff.2 fun e' => h ?_)⟩
  rw [← e, e', map_zero, zero_mul]

theorem v603401 (h0 : ∀ α, 0 < m α) (hm : ∀ α β, m (α + β) = m α * m β) (P Q : MvPolynomial σ M) :
    top v m (P * Q) = top v m P * top v m Q := by
  have h1 : ∀ α β, v (P.coeff α * Q.coeff β) * m (α + β) = v (P.coeff α) * m α * (v (Q.coeff β) * m β) :=
    fun α β => by rw [map_mul, hm, mul_mul_mul_comm]
  refine le_antisymm (Finset.sup_le fun n _ => ?_) ?_
  · rw [MvPolynomial.coeff_mul, ← le_div_iff₀ (h0 n)]
    refine v.map_sum_le fun x hx => ?_
    rw [le_div_iff₀ (h0 n), ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, h1]
    exact mul_le_mul' (v581318 v m P _) (v581318 v m Q _)
  by_cases h : top v m P * top v m Q = 0
  · simp [h]
  obtain ⟨A, hA, hA'⟩ := w641148 v m (left_ne_zero_of_mul h)
  obtain ⟨B, hB, hB'⟩ := w641148 v m (right_ne_zero_of_mul h)
  obtain ⟨a, ha, b, hb, hu⟩ := UniqueSums.uniqueAdd_of_nonempty hA hB
  have h2 := h1 a b
  rw [(hA' a).1 ha, (hB' b).1 hb] at h2
  refine le_trans (le_of_eq ?_) (v581318 v m _ (a + b))
  rw [MvPolynomial.coeff_mul, v.map_sum_eq_of_lt (j := (a, b)) (by simp) fun x hx => ?_, h2]
  rw [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton] at hx
  refine lt_of_mul_lt_mul_right ?_ (h0 (a + b)).le
  rw [h2, ← hx.1, h1]
  rcases (v581318 v m P x.1).lt_or_eq with e | e
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos e (v581318 v m Q _) zero_le
      (pos_iff_ne_zero.2 (right_ne_zero_of_mul h))
  rcases (v581318 v m Q x.2).lt_or_eq with e' | e'
  · exact e ▸ mul_lt_mul_of_pos_left e' (pos_iff_ne_zero.2 (e ▸ left_ne_zero_of_mul h))
  · exact (hx.2 (Prod.ext_iff.2 (hu ((hA' _).2 e) ((hB' _).2 e') hx.1))).elim

end w465438

open w465438 in
theorem w776733 : w720595 := by
  intro M σ _ v q hq
  refine ⟨⟨⟨⟨top v fun α => α.prod fun i n => q i ^ n, by simp [top]⟩, ?_, v603401 v _ (fun α => ?_) fun α β => ?_⟩,
    fun P Q => Finset.sup_le fun α _ => ?_⟩, fun P => rfl⟩
  · change top _ _ (MvPolynomial.monomial 0 1) = 1
    simp only [top, MvPolynomial.support_monomial]
    simp
  · exact Finset.prod_pos fun i _ => pow_pos (pos_iff_ne_zero.2 (hq i)) _
  · exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  · rw [MvPolynomial.coeff_add]
    refine (mul_le_mul_left (v.map_add _ _) _).trans ?_
    rw [max_mul]
    exact max_le_max (w465438.v581318 v (fun α => α.prod fun i n => q i ^ n) P α)
      (w465438.v581318 v (fun α => α.prod fun i n => q i ^ n) Q α)

end w439130.w034418.v610620
