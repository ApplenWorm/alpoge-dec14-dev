module
public import P.M02841

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma w904772 (p : Prop) : (v777704 p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [v777704, hp]

lemma w234351 (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : w599270, ∀ c, a c = v777704 (s = some c) := by
  simp only [w077934, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

lemma w015322 (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → w599270, (v777704 (w528058 σ st) * v777704 (∀ v c, a v c = v777704 (st v = some c)) : w654877) =
      v777704 (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => w234351 (a v) (h v)
  have key : ∀ st : V → w599270, (∀ v c, a v c = v777704 (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [w279204 (key _), mul_comm (v777704 (w528058 σ _) : w654877), w967944]
  refine w279204 (forall_congr' fun c => ?_)
  simp_rw [hs, w904772]

lemma w716250 [Fintype B] (σ : ℕ) (g : V → w599270 → w654877) (g' : V → (Bool ⊕ B → F) → w654877)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → w599270, v777704 (w528058 σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, v777704 (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → w599270, v777704 (w528058 σ st) * ∏ v, g v (st v)
      = ∑ st : V → w599270, ∑ β : V → Bool ⊕ B → F,
          v777704 (w528058 σ st) * v777704 (∀ v c, β v (.inl c) = v777704 (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, w781523, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → w599270,
          v777704 (w528058 σ st) * v777704 (∀ v c, β v (.inl c) = v777704 (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (w015322 σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma w129733 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → w654877) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end w357961.v810778
