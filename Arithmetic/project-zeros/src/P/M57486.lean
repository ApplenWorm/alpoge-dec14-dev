module

public import P.M24752
public import P.M23836
public import P.M48199

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w686663

open w883580 w357961 w357961.w080701 w903466

private theorem w577810 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono fun ω hω => h ω hω

private theorem w314462 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B := by
  unfold v780494
  have h : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
  rw [h]
  exact measureReal_union_le _ _

private theorem w735879 {ι : Type} (s : Finset ι) (A : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, v780494 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : v780494 (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) ≤ v780494 (fun _ => False) :=
      w577810 fun ω ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    refine h.trans (le_of_eq ?_)
    simp [v780494]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : v780494 (fun ω => ∃ j ∈ insert i s, A j ω) ≤ v780494 (fun ω => A i ω ∨ ∃ j ∈ s, A j ω) := by
      refine w577810 fun ω ⟨j, hj, hA⟩ => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inl hA
      · exact Or.inr ⟨j, hj, hA⟩
    have h2 := w314462 (A i) fun ω => ∃ j ∈ s, A j ω
    linarith

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem w368512 {sc : w816080} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (g : Matrix σ σ ℤ) {P : Nat.Primes} (hP : P ∈ sc.ω.S) {X : ∀ α, w131897 → ZMod (q α)}
    {X' : ∀ α, w131897 → ZMod (q' α)} (hX : w369767 fun ω α => X α ω)
    (w477127 : ∀ α, v780494 (fun ω => w136914 (X' α) ω ≠ ∑ β, g α β * w136914 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4) :
    ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) ∧
      (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (w136914 (X α)) ω) ≤ sc.τ / 40) ∧
      ∀ α, v780494 (fun ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
        w398963 _ (w136914 (X' α)) ω) ≤ sc.τ := by
  classical
  set N := Fintype.card σ with w204067
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT : 100 ≤ sc.T := sc.w487912
  have he : 0 < sc.e := sc.w126749
  have w251178 : sc.e ≤ 1 / sc.T := sc.w174030
  have he1 : sc.e ≤ 1 / 100 := w251178.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have w551961 : 0 < sc.τ := sc.w282656
  have hτ1 : sc.τ ≤ 1 := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact sc.w840497.trans (pow_le_one₀ h0 h1)
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w773064 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) w768970 _
  have w190203 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w740289 : ∀ α, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α) ≤ sc.τ / 40 := fun α => by
    have h1 := hq α
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.Y ^ sc.n / q α :=
      div_le_div_of_nonneg_right w773064 (w190203 α).le
    have h3 : (N : ℝ) * (10 * sc.Y ^ sc.n / q α) = 10 * ((N : ℝ) * (sc.Y ^ sc.n / q α)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [h3] at h1
    linarith
  have hN1 : ∀ α : σ, (1 : ℝ) ≤ N := fun α => by
    haveI : Nonempty σ := ⟨α⟩
    exact_mod_cast Fintype.card_pos
  have w313712 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.τ / 40 := fun α => by
    have h0 : 0 ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α := by positivity
    have h1 := w740289 α
    have h2 := hN1 α
    nlinarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ 1 := (w313712 α).trans (by linarith)
    rw [div_le_one (w190203 α)] at h2
    exact_mod_cast h2
  obtain ⟨E, w904687, w748464⟩ := w177933 hX hm
  refine ⟨E, w904687, fun α => (w748464 α).trans (w313712 α), fun α => ?_⟩
  have w373821 : ∀ ω, (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
      w398963 _ (w136914 (X' α)) ω →
      w136914 (X' α) ω ≠ ∑ β, g α β * w136914 (X β) ω ∨ ∃ β ∈ Finset.univ, E β ω ≠ w398963 _ (w136914 (X β)) ω := by
    intro ω w713276
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply w713276
    simp only [w398963, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact congrArg _ (h2 β (Finset.mem_univ β))
  have hsum : ∑ β, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β ≤ sc.τ / 40 := by
    have h1 : ∑ β, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β) ≤ ∑ _β : σ, sc.τ / 40 :=
      Finset.sum_le_sum fun β _ => w740289 β
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w204067] at h1
    exact le_of_mul_le_mul_left h1 (by linarith [hN1 α])
  have s1 := (w577810 w373821).trans (w314462 _ _)
  have s2 : v780494 (fun ω => ∃ β ∈ Finset.univ, E β ω ≠ w398963 _ (w136914 (X β)) ω) ≤
      ∑ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (X β)) ω) :=
    w735879 Finset.univ fun β ω => E β ω ≠ w398963 _ (w136914 (X β)) ω
  have w624511 : ∑ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (X β)) ω) ≤ sc.τ / 40 :=
    (Finset.sum_le_sum fun β _ => w748464 β).trans hsum
  linarith [w477127 α]

end w920300.v476208.w686663
