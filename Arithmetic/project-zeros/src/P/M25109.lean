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
  {A : w617791 x w} (w859874 : w547491 J w613442 T x w) (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w)
  (e : (Option (w492462 x) ⊕ w227138 x) ⊕ T ↪ T')

def w666263 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ w613442) → F), w071100 (fun j k => c (j, k)) →
  ∀ z y, w859874 κ (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * w876548 y b

lemma w517655 {c : J → Bool ⊕ w613442 → F} {π : J → J} (h : v601406 c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {w859874} {c : J → Bool ⊕ w613442 → F} {m : J → w704268 x → F} {Y : w227138 x → w468266 J T x w → F}
  {f₁ f₂ : Bool × w559729 J x → F}
lemma w383403.w620961 (h : w383403 w859874 c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [w950762]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, w573381, w950762 (I := J), h.one, w410996]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => w517655 (w315304 c h.w985925) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma w383403.w596201 (h5 : w666263 w859874) (h : w383403 w859874 c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, w717654]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (w435435 (L := Unit) (w315304 c h.w985925) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [w254539]; exact (sum_congr rfl fun j _ => w950762 _).trans sum_comm

lemma w350769 (z : w091238 J w613442 T x w → F) : wt (fun j => v153280 w368920 em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [w377246, w254539, w254539, Fintype.sum_option]; rfl

lemma w827253 (h1 : w359708 A) (h5 : w666263 w859874) {N : ℕ} (hN : card J ≤ N) {z : w091238 J w613442 T x w → F}
    (h : w169090 A w859874 z * w682678 (v153280 w368920 em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, w464261 x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => v153280 w368920 em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := w911722 _ w368920 em e h1 h
  have w630743 := L.w620961
  have w367541 := L.w596201 h5
  have ha := w569586 fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have w579066 : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at w630743 w367541 ha hN
  rw [w350769]; push_cast
  simp only [w464261, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at w630743 w367541 p ⊢
  nlinarith [mul_le_mul_of_nonneg_right w630743 w579066,
    mul_le_mul_of_nonneg_right w367541 (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha w579066, mul_le_mul_of_nonneg_right hN w579066,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) w579066,
    mul_nonneg w579066 p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) w579066) p]
end
end w357961.v810778.w787142
