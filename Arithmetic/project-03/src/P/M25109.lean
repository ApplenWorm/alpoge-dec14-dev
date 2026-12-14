module

public import P.M61990

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J w613442 T T' : Type} [Fintype J] [Fintype w613442] [Fintype T] [Fintype T']
  {A : w617791 x w} (w859874 : w547491 J w613442 T x w) (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w) (e : (Option (w492462 x) ⊕ w227138 x) ⊕ T ↪ T')

def w666263 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ w613442) → F), w071100 (fun j k => c (j, k)) →
  ∀ z y, w859874 κ (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * w876548 y b

lemma w517655 {c : J → Bool ⊕ w613442 → F} {π : J → J} (h : v601406 c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  have k' : ∀ a b : F, a ≠ b → a ≠ 1 → b = 1 := by decide
  have := card_filter_add_card_filter_not (s := univ.filter (b · = 1)) (c · (.inl false) = 1)
  have : #{j | b j = 1 ∧ ¬ c j (.inl false) = 1} ≤ #{j | b j = 1 ∧ c j (.inl false) = 1} := by
    refine card_le_card_of_injOn π (fun j o => ?_) fun i _ j _ o => by rw [← (h i).1, o, (h j).1]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at o ⊢
    exact ⟨e j ▸ o.1, k' _ _ ((h j).2.2 (not_not.1 fun n => v327271.2 (z j n) o.1)).1 o.2⟩
  simp only [wt, k, filter_filter] at *
  omega

variable {w859874} {c : J → Bool ⊕ w613442 → F} {m : J → w704268 x → F} {Y : w227138 x → w468266 J T x w → F} {f₁ f₂ : Bool × w559729 J x → F}
lemma w383403.w620961 (h : w383403 w859874 c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  have a : ∑ j, w573381 (fun r => m j (.inl r)) ≤ 2 * ∑ b, wt fun j => f₁ (b, j) := by
    simp only [w573381, h.one, w410996, mul_sum]
    rw [w950762 fun j b => m j (.inl (.inl b))]
    exact sum_le_sum fun b _ => w517655 (w315304 c h.w985925) (fun j o => congrFun ((h.ok j).1 o) _)
      fun j => congrFun (h.eq j) _
  rw [← w950762 fun j r => m j (.inl r)]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (by simp) (Nat.mul_le_mul_left _ a)

lemma w383403.w596201 (h5 : w666263 w859874) (h : w383403 w859874 c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤ 2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, h₀⟩ := h.tr
  simp only [h.two, w717654, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => le_trans (le_of_eq ?_) (sum_le_sum fun b _ =>
    h5 κ.2 _ (w200995 (L := Unit) (w315304 c h.w985925) h.ok h.eq κ).1 _ _ (h₀ κ) b)
  simp only [w268307, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  omega

lemma w350769 (z : w091238 J w613442 T x w → F) : wt (fun j => v153280 w368920 em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [w377246, w254539, w254539, Fintype.sum_option]
  rfl

lemma w827253 (h1 : w359708 A) (h5 : w666263 w859874) {N : ℕ} (hN : card J ≤ N) {z : w091238 J w613442 T x w → F}
    (h : w169090 A w859874 z * w682678 (v153280 w368920 em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, w464261 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => v153280 w368920 em e z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
      ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) + wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := w911722 w859874 w368920 em e h1 h
  have w747348 := L.w620961
  have w583709 := L.w596201 h5
  have w462446 := w569586 fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have w810668 : ((x + 2) * (N * w / (2 * (x + 2))) : ℝ) = N * w / 2 := by field_simp
  rw [w350769, sum_add_distrib, ← Fintype.sum_prod_type' fun h κ =>
    w464261 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true)))), w810668, sum_add_distrib (M := ℕ)]
  simp only [w464261, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_bool, nsmul_eq_mul, Prod.mk.eta]
  generalize ∑ b, wt (fun j => z (.inl (.inr (.inr (b, j))))) = n₁ at *
  generalize ∑ b, wt (fun j => z (.inr (.inr (b, j)))) = n₂ at *
  rify at w747348 w583709 w462446 hN
  push_cast
  have w579066 : (0 : ℝ) ≤ w := w.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right w747348 w579066, mul_le_mul_of_nonneg_right w462446 w579066, mul_le_mul_of_nonneg_right hN w579066,
    mul_le_mul_of_nonneg_left w583709 (show (0 : ℝ) ≤ (x + 2) * w by positivity),
    (by positivity : (0 : ℝ) ≤ x * w * n₁), (by positivity : (0 : ℝ) ≤ w * n₁), (by positivity : (0 : ℝ) ≤ N * w)]

end
end w357961.v810778.w787142
