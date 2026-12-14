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
  cases b
  exacts [Function.injective_id, (π k).injective]

def Lift {F : Type} [AddCommGroup F] (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X')
    (ε : X' × F ≃ X) (v : D → X' → F) : Prop :=
  (∀ k o f, π k (ε (o, f)) = ε (π' k o, f + v k o)) ∧ ∀ k o, π' k o = o → v k o = 0

lemma w300727 {C : Type} [Fintype C] (hC : 2 * Fintype.card D < Fintype.card C)
    (π : D → Equiv.Perm X) : ∃ χ : X → C,
    ∀ k o, π k o ≠ o → χ (π k o) ≠ χ o := by
  suffices H : ∀ S : Finset X, ∃ χ : X → C,
      ∀ k o, o ∈ S → π k o ∈ S → π k o ≠ o → χ (π k o) ≠ χ o by
    obtain ⟨χ, hχ⟩ := H univ
    exact ⟨χ, fun k o => hχ k o (mem_univ _) (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => (Fintype.card_pos_iff.mp (by omega) : Nonempty C).some, by simp⟩
  | insert a S ha ih =>
    obtain ⟨χ, hχ⟩ := ih
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
      (s := univ.image (fun k => χ (π k a)) ∪ univ.image (fun k => χ ((π k).symm a)))
      ((card_union_le _ _).trans_lt <| (add_le_add card_image_le card_image_le).trans_lt <| by
        simpa [two_mul] using hC)
    simp at hc
    exact ⟨Function.update χ a c, fun k o ho hp hk => by
      grind [Function.update_apply, Equiv.symm_apply_apply, mem_insert]⟩

lemma w096863 {C L : Type} [Fintype C] [Fintype L] {i j : C} (h : i ≠ j) (p : (C → L) → Prop)
    (hp : ∀ f g, p f → p g → f i = g i ∧ f j = g j) :
    #{f | p f} * Fintype.card L ^ 2 ≤ Fintype.card (C → L) := by
  have key := card_le_card_of_injOn (s := univ.filter p ×ˢ (univ : Finset (L × L))) (t := univ)
    (fun x => Function.update (Function.update x.1 i x.2.1) j x.2.2) (fun _ _ => mem_univ _) ?_
  · simpa [sq] using key
  rintro ⟨f, a, b⟩ hx ⟨g, a', b'⟩ hy he
  have := hp f g (by simpa using hx) (by simpa using hy)
  simp only [funext_iff, Function.update_apply] at he
  simp only [Prod.mk.injEq, funext_iff]
  grind

lemma w567389 {ι : Type} [Fintype ι] (p : ι → Prop) (f : ι → ℝ) :
    (∑ i, if p i then f i else 0) ^ 2 ≤ #{i | p i} * ∑ i, if p i then f i ^ 2 else 0 := by
  rw [← sum_filter, ← sum_filter]
  exact sq_sum_le_card_mul_sum_sq

lemma w263462 {a b K : ℕ} (h : a < b) : a * K + 1 ≤ b * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) (show a + 1 ≤ b from h)]

end
end w933934
