module
public import P.M45971
public import P.M30674

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.v690086.w993584.w984843
open w357961 w357961.w080701 w883580.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace w647649

theorem w370327 {ι : Type} (s : Finset ι) (A : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, v780494 (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (v724198.w206529 fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (v724198.w268309 (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem w332575 {q : ℕ} [NeZero q] {X : w131897 → w778835 D q} (hX : w369767 X) (j : D) :
    w369767 (fun ω => X ω j) :=
  ((w834876 (E := fun (j : D) (ω : w131897) => X ω j)).1 hX).1 j

theorem w849020 (b : Module.Basis D ℤ O) {q : ℕ} (x : w778835 D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    w136914 b (w251105 b x t) = w136914 b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [w136914, w251105, w909024, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end w647649

open w647649 in
theorem w155340 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : w131897 → w778835 D q} (hX : w369767 X)
    {t : w131897 → O} (hi : Indep X t) {B : ℝ} (hB : ∀ ω j, |((b.repr (t ω) j : ℤ) : ℝ)| ≤ B) :
    v780494 (fun ω => w136914 b (w251105 b (X ω) (t ω)) ≠ w136914 b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have w069565 : ∀ j, v780494 (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    v724198.w401992 (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (w332575 hX j)
      (hi.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => hB ω j)
  calc v780494 _ ≤ v780494 (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine v724198.w344807 fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (w849020 b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), v780494 (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      w370327 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), (B / q) := Finset.sum_le_sum fun j _ => w069565 j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end w883580.Field.v690086.w993584.w984843
