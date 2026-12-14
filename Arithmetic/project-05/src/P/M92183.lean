module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open Polynomial w439130.V.w618655 w351061

variable {F : Type} [Field F]

private def w581235 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem w461029 {k : ℕ} (x : Fin (k + 1) → F) :
    (w581235 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem w395725 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (w581235 x).coeff n = 0 ∨ ∃ j, (w581235 x).coeff n = x j := by
  simp only [w581235, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < k + 1
  · refine Or.inr ⟨⟨n, h⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun e => absurd (Fin.ext e.symm) hj
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    simp only [ite_eq_right_iff]
    intro e
    have := j.2
    omega

private theorem w817464 {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    w581235 (fun j : Fin (k + 1) => p.coeff j) = p := by
  rw [w581235, Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem w977869 {k : ℕ} (x : Fin (k + 1) → F) (A : F[X]) (i : ℕ) :
    (w581235 x * A).coeff i =
      ∑ j : Fin (k + 1), (if (j : ℕ) ≤ i then A.coeff (i - j) else 0) * x j := by
  simp only [w581235, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def w085523 (g k : ℕ) (A B : F[X]) :
    Matrix (Fin (2 * g + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) F :=
  fun i => Sum.elim (fun j => if (j : ℕ) ≤ i then A.coeff (i - j) else 0)
    (fun j => if (j : ℕ) ≤ i then B.coeff (i - j) else 0)

private theorem w751160 (g k : ℕ) (A B : F[X])
    (x : Fin (k + 1) ⊕ Fin (k + 1) → F) (i : Fin (2 * g + 1)) :
    (w085523 g k A B).mulVec x i =
      (w581235 (x ∘ Sum.inl) * A + w581235 (x ∘ Sum.inr) * B).coeff i := by
  simp [Matrix.mulVec, dotProduct, w085523, Fintype.sum_sum_type, w977869]

section NumberField

variable [NumberField F]

private theorem w871014 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : w499515 b (w581235 x) := by
  refine ⟨(w461029 x).trans hk, fun n => ?_⟩
  rcases w395725 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem w144757 {g k : ℕ} {A B : F[X]} (hA : w499515 g A)
    (hB : w499515 g B) (i : Fin (2 * g + 1)) (j : Fin (k + 1) ⊕ Fin (k + 1)) :
    ht (w085523 g k A B i j) ≤ g := by
  rcases j with j | j <;> simp only [w085523, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp [hA.2, hB.2]

private theorem w991631 {G : ℕ → ℕ} (h : w767388 G) (g : ℕ) :
    (8 * (2 * g + 3)) ^ (2 * g + 1) * (g + 1) ≤ G^[6] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.v707039 (h.w016201 2 g) (h.w397981 g)
  have h₄ : 8 * (2 * g + 3) ≤ G^[4] g := le_trans (by nlinarith) (h.v904578 h₃ h₃)
  have w565975 : 2 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.v904578 h₃ h₃)
  have h₅ : g + 1 ≤ G^[5] g := h.up (le_trans (by omega) h₃) (by norm_num)
  exact h.v904578 (h.v049081 h₄ w565975) h₅

theorem w258539 : w246625 := by
  intro G G' hG w417285 g k F _ _ A B D hk hA hB hD ⟨u₀, v₀, w407711, hv₀, h₀⟩
  obtain ⟨x, hx, hxb⟩ := w417285 F _ _ (w085523 g k A B) (fun i => D.coeff i) g
    (Nat.cast_nonneg g) (w144757 hA hB) (fun i => hD.2 i)
    ⟨Sum.elim (fun j => u₀.coeff j) (fun j => v₀.coeff j), funext fun i => by
      rw [w751160, Sum.elim_comp_inl, Sum.elim_comp_inr, w817464 w407711,
        w817464 hv₀, h₀]⟩
  have hN := hG.le (w991631 hG.1 g) (by norm_num)
  have w009056 : k ≤ G' g := hk.trans (hG.le (hG.1.w016201 0 g) (by norm_num))
  have hbound (j) : ht (x j) ≤ G' g := by
    refine (hxb j).trans ?_
    have w942730 : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (8 * (((k + 1 + (k + 1) : ℕ) : ℝ) + 1)) ^ (2 * g + 1) * ((g : ℝ) + 1)
        ≤ (8 * (2 * g + 3)) ^ (2 * g + 1) * ((g : ℝ) + 1) := by
          gcongr (8 * ?_) ^ _ * _
          push_cast
          linarith
      _ ≤ G' g := by exact_mod_cast hN
  refine ⟨w581235 (x ∘ Sum.inl), w581235 (x ∘ Sum.inr), w461029 _,
    w461029 _, w871014 _ w009056 fun j => hbound _,
    w871014 _ w009056 fun j => hbound _, ?_⟩
  ext n
  by_cases hn : n < 2 * g + 1
  · have := congrFun hx ⟨n, hn⟩
    rwa [w751160] at this
  · have w795580 : (w581235 (x ∘ Sum.inl) * A + w581235 (x ∘ Sum.inr) * B).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by omega : 2 * g < n) <;>
        refine natDegree_mul_le.trans ?_
      · have := w461029 (x ∘ Sum.inl); have := hA.1; omega
      · have := w461029 (x ∘ Sum.inr); have := hB.1; omega
    rw [coeff_eq_zero_of_natDegree_lt w795580, coeff_eq_zero_of_natDegree_lt (by have := hD.1; omega)]

end NumberField

end w387988.w206840
