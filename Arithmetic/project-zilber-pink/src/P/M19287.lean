module

public import P.M50867
public import P.M24918
public import P.M59972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w648287
open w357961 w357961.w080701 w883580.Field w004462

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem w738094 (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : w131897 → w778835 D q} {Y : w131897 → w778835 D N} {W : w131897 → w778835 D M} (hY : w369767 Y)
    (hX' : ∀ ω, X' ω = X ω + w909024 b q (π * w136914 b (Y ω)) -
      w909024 b q (π * w136914 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    v780494 (fun ω => X' ω ≠ w251105 b (X ω) (-(π * w136914 b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ w251105 b (X ω) (-(π * w136914 b (W ω))) → ∃ j, N - M ≤ (Y ω j).val := by
    intro ω w713276
    by_contra hno
    push_neg at hno
    apply w713276
    have w573381 : ∀ j, (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
      intro j
      have hW : (W ω j).val < M := ZMod.val_lt _
      have hlt := hno j
      have hsum : (Y ω j).val + (W ω j).val < N := by omega
      have w556780 : (W ω j).val < N := by omega
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt w556780]
      exact hsum
    have hiv : w136914 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = w136914 b (Y ω) + w136914 b (W ω) := by
      simp only [w883580.Field.w136914, w573381, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hneg : w909024 b q (-(π * w136914 b (W ω))) = -w909024 b q (π * w136914 b (W ω)) := by
      rw [← w011221, map_neg, w011221]
    rw [hX' ω, hiv, mul_add, w575385, w251105, hneg]
    abel
  have hY' : ∀ j, w369767 fun ω => Y ω j := fun j => ((w834876 (E := fun j ω => Y ω j)).1 hY).1 j
  calc v780494 _ ≤ v780494 (fun ω => ∃ j, N - M ≤ (Y ω j).val) := w961856.w283086 key
    _ ≤ ∑ j, v780494 (fun ω => N - M ≤ (Y ω j).val) := w370327 (fun j ω => N - M ≤ (Y ω j).val)
    _ ≤ ∑ _j : D, τ := by
        apply Finset.sum_le_sum
        intro j _
        have hMN : N - (N - M) ≤ M := by omega
        calc v780494 _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := w961856.w386162 (hY' j) _
          _ ≤ (M : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN.le
              exact_mod_cast hMN
          _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM
    _ = (Fintype.card D : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem w747847 {h n : ℕ} [NeZero h] [NeZero n] [NeZero (n * h ^ 2)] [NeZero (h * n)]
    {V₀ : w131897 → w778835 D (h ^ 2)} {H : w131897 → w778835 D h} {Lt Y₀ : w131897 → w778835 D n} (hH : w369767 H) :
    v780494 (fun ω => (fun j => (((V₀ ω j).val * n + (Y₀ ω j).val : ℕ) : ZMod (n * h ^ 2)) +
             ((((((H ω j).val * n + (Lt ω j).val : ℕ) : ZMod (h * n)) - (((Y₀ ω j).val : ℕ) : ZMod (h * n))).val : ℕ) :
               ZMod (n * h ^ 2))) ≠
      fun j => (((V₀ ω j + (((H ω j).val : ℕ) : ZMod (h ^ 2))).val * n + (Lt ω j).val : ℕ) : ZMod (n * h ^ 2))) ≤
      (Fintype.card D : ℝ) / h := by
  have gen : ∀ f g : w131897 → w778835 D (n * h ^ 2),
      v780494 (fun ω => f ω ≠ g ω) ≤ ∑ j, v780494 (fun ω => f ω j ≠ g ω j) := fun f g =>
    (w961856.w283086 fun ω hfg => Function.ne_iff.mp hfg).trans
      (w370327 (fun j ω => f ω j ≠ g ω j))
  have w837062 : ∀ j, w369767 fun ω => H ω j := fun j => ((w834876 (E := fun j ω => H ω j)).1 hH).1 j
  refine (gen _ _).trans ?_
  calc ∑ j, _ ≤ ∑ _j : D, (1 : ℝ) / h := by
        apply Finset.sum_le_sum
        intro j _
        exact w961856.w924853 (D := n) (V₀ := fun ω => V₀ ω j) (L := fun ω => Lt ω j)
          (Y₀ := fun ω => Y₀ ω j) (w837062 j)
    _ = (Fintype.card D : ℝ) / h := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end w883580.Field.w648287
