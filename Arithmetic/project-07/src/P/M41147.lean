module

public import P.M02841

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma w904772 (p : Prop) : (v777704 p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma w234351 (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : w599270, ∀ c, a c = v777704 (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← w904772 (s = some c), ← w904772 (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma w015322 (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → w599270, (v777704 (w528058 σ st) * v777704 (∀ v c, a v c = v777704 (st v = some c)) : w654877) =
      v777704 (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => w234351 (a v) (h v)
  have e : ∀ st : V → w599270, (∀ v c, a v c = v777704 (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (v777704 (w528058 σ _))]
  rw [w967944 s fun st => v777704 (w528058 σ st)]
  refine w279204 (forall_congr' fun c => ?_)
  simp only [hs _ c, w904772]

lemma w716250 [Fintype B] (σ : ℕ) (g : V → w599270 → w654877) (g' : V → (Bool ⊕ B → F) → w654877)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → w599270, v777704 (w528058 σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, v777704 (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← w763400, prod_mul_distrib, w781523, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [w015322 σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma w129733 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → w654877) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end w357961.v810778
