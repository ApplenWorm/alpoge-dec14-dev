module
public import Q.M46942
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace w933934
open Finset w552359
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

variable {D D' X X' w309906 R Λ : Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype w309906] [Fintype R] [Fintype Λ] {c c' nR w972062 K K' : ℕ} {Ψ w306442 : ℝ}

variable {en : D → Bool → w309906 → X}

abbrev w488775 (z : ℕ) (Λ : Type) := ℕ × (Bool × Bool) × (Bool → Fin z → Λ)
def w488775.v204373 {z} (b : w488775 z Λ) : ℕ := if b.2.1.1 = b.2.1.2 then 0 else b.1

def w855738 (π : D → Equiv.Perm X) (k : D) (b : Bool) : X → X := cond b (π k) id
lemma w576120 (π : D → Equiv.Perm X) (k b) : (w855738 π k b).Injective := by
  cases b; exacts [Function.injective_id, (π k).injective]

def Lift {F : Type} [AddCommGroup F] (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × F ≃ X)
    (v : D → X' → F) : Prop :=
  (∀ k o f, π k (ε (o, f)) = ε (π' k o, f + v k o)) ∧ ∀ k o, π' k o = o → v k o = 0

lemma w300727 {C : Type} [Fintype C] (hC : 2 * Fintype.card D < Fintype.card C)
    (π : D → Equiv.Perm X) : ∃ χ : X → C,
    ∀ k o, π k o ≠ o → χ (π k o) ≠ χ o := by
  have : ∀ s : Finset X, ∃ χ : X → C,
      ∀ k, ∀ o ∈ s, π k o ∈ s → π k o ≠ o → χ (π k o) ≠ χ o := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => (Fintype.card_pos_iff.1 (by omega)).some, by simp⟩
    | insert a s ha ih =>
      obtain ⟨χ, h⟩ := ih
      obtain ⟨u, hu⟩ : ∃ u, ∀ k : D ⊕ D, χ (k.elim (π · a) fun k => (π k).symm a) ≠ u := by
        by_contra hh; push Not at hh
        have := Fintype.card_le_of_surjective _ hh
        simp at this; omega
      refine ⟨Function.update χ a u, fun k o h1 h2 h3 => ?_⟩
      have := hu (.inl k); have := hu (.inr k); have := (π k).symm_apply_apply o
      have := h k o
      simp only [Function.update_apply, Sum.elim_inl, Sum.elim_inr, mem_insert] at *
      grind
  exact (this univ).imp fun χ h k o => h k o (mem_univ _) (mem_univ _)

lemma w096863 {C L : Type} [Fintype C] [Fintype L] {i j : C} (h : i ≠ j) (p : (C → L) → Prop)
    (hp : ∀ f g, p f → p g → f i = g i ∧ f j = g j) :
    #{f | p f} * Fintype.card L ^ 2 ≤ Fintype.card (C → L) := by
  have := Fintype.card_le_of_injective (fun s : {f // p f} × L × L =>
    Function.update (Function.update s.1.1 i s.2.1) j s.2.2) (by
      rintro ⟨⟨f, hf⟩, a, b⟩ ⟨⟨g, hg⟩, a', b'⟩ H
      have := hp f g hf hg
      have h1 := congrFun H i; have h2 := congrFun H j
      simp [h] at h1 h2 ⊢
      refine ⟨funext fun k => ?_, h1, h2⟩
      have := congrFun H k
      simp only [Function.update_apply] at this; grind)
  simpa [Fintype.card_subtype, sq] using this

lemma w567389 {ι : Type} [Fintype ι] (p : ι → Prop) (f : ι → ℝ) :
    (∑ i, if p i then f i else 0) ^ 2 ≤ #{i | p i} * ∑ i, if p i then f i ^ 2 else 0 := by
  simp only [← sum_filter]; exact sq_sum_le_card_mul_sum_sq

lemma w263462 {a b K : ℕ} (h : a < b) : a * K + 1 ≤ b * (K + 1) := by nlinarith

end
end w933934
