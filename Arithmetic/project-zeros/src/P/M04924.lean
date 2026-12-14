module
public import P.M09420
public import P.M22129

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

theorem w333912 (n k m : ℕ) [NeZero m] (hk : k ≤ n) (a c : ℤ) (ℓ H : ℕ → w131897 → ℤ) (ε : ℕ → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hY : ∀ j < n + 1, ∃ (Q : ℕ) (_ : NeZero Q) (Y : w131897 → ZMod Q), w369767 Y ∧ ℓ j = w136914 Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n + 1, Indep (ℓ j) (w723862 (n + 1) ℓ (j + 1)))
    (w800715 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n →
      v780494 (fun ω => H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) ≤ w) :
    ∃ E : w131897 → (Fin (n + 1) → ZMod m), w369767 E ∧
      v780494 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ w398963 m (H j) ω) ≤
        ∑ j : Fin (n + 1), ε j + n * w := by
  obtain ⟨G, w690464, w415612⟩ := w469827 (n + 1) m ℓ ε hY hI
  refine ⟨fun ω => w881442 n k m a c (G ω), w674758 w690464, ?_⟩
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ w881442 n k m a c (G ω) j ≠ w398963 m (H j) ω) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ w398963 m (ℓ j) ω) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) := by
    intro ω ⟨j, hjk, w713276⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply w713276
    have hjl := j.isLt
    by_cases hjn : (j : ℕ) = n
    · have w999132 : k < n := by omega
      have hH : H j = ℓ j := by   rw [hjn]; exact htop w999132
      simp only [w881442]
      rw [if_pos (Or.inr hjn),    h1 j (Finset.mem_univ _), hH]
    · by_cases w195378 : (j : ℕ) < k
      · simp only [w881442]
        rw [if_pos (Or.inl (by omega)), h1 j (Finset.mem_univ _), w800715 j w195378]
      · have hkj : k < j := by omega
        have w971654 : (j : ℕ) < n := by omega
        simp only [w881442]
        rw [if_neg (by omega)]
        refine w831750          (G ω) (fun i => ℓ i ω) (fun i => H i ω) ?_ ?_ ?_ hkj w971654
        · rw [h1 (Fin.last n) (Finset.mem_univ _)]
          simp only [w398963, Fin.val_last]
          rw [htop (by omega)]
        · intro i hi hki
          rw [h1 ⟨i, by omega⟩ (Finset.mem_univ _)]
          rfl
        · intro i hki w660186
          exact h2 i (Finset.mem_Ioo.mpr ⟨hki, w660186⟩)
  calc v780494 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ w881442 n k m a c (G ω) j ≠ w398963 m (H j) ω)
      ≤ v780494 (fun ω => (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ w398963 m (ℓ j) ω) ∨
          (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω))) :=
        v724198.w344807 hsub
    _ ≤ v780494 (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ w398963 m (ℓ j) ω) +
          v780494 (fun ω => ∃ j ∈ Finset.Ioo k n,
            H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) :=
        v724198.w268309 fun ω h1 h2 h => h.elim h1 h2
    _ ≤ ∑ j : Fin (n + 1), ε j + ∑ j ∈ Finset.Ioo k n, w :=
        add_le_add (le_trans (w370327 _ _) (Finset.sum_le_sum fun j _ => w415612 j))
          (le_trans (w370327 _ _) (Finset.sum_le_sum fun j hj =>
            hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2))
    _ ≤ ∑ j : Fin (n + 1), ε j + n * w := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact_mod_cast (by omega : n - k - 1 ≤ n)

end w883580
