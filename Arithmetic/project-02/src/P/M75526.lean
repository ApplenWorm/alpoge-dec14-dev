module
public import P.M26692
public import P.M12909

@[expose] public section

noncomputable section
namespace w439130.v262029.w451509.w402570
open w313156 NumberField Height MvPolynomial Module w439130.V.v878938 w439130.V.w618655 w439130.V.w618655.w798481 System
open Fintype (card)

namespace w074647

open w439130.V.w618655.w798481.w335817

theorem w179756 {G : ℕ → ℕ} (hG : w767388 G) (n d : ℕ) : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
  (by nlinarith [Nat.zero_le n, Nat.zero_le d] : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans ((w612744 (n + d)).trans (hG.2 (n + d)))

theorem w097644 {G G' : ℕ → ℕ} (hG : Lift G G') (n d : ℕ) : G (G (4 * (n + 1) ^ 2 + d)) ≤ G' (n + d) :=
  (hG.1.1 (hG.1.1 (w179756 hG.1 n d))).trans (w632534 hG _)

theorem w881756 {n g : ℕ} (hg : 4 * (n + 1) ^ 2 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    1 / ((g : ℝ) + 1) * (n * T) ≤ 1 / ((n : ℝ) + 1) * T := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) * (n + 1) ≤ (g : ℝ) + 1 := by
    have : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at this
    nlinarith
  nlinarith

end w074647

open w439130.V.w618655.w798481.w335817 w074647 in
theorem w744943 : w991557 := by
  intro euler G G' hG quot w683356 w475112 S lead n d hl hn hρ F _ _ hd x v hyp hnx
  classical
  have w091544 : card (S.v810589 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ w868765).trans hn
  have hsize : card (S.v810589 lead ⊕ S.ν) + card (v696134 S) ≤ 4 * (n + 1) ^ 2 + d := by
    have h : card (v696134 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [v696134, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have w099264 : ∀ i, v992012 (4 * (n + 1) ^ 2 + d) (w297194 lead i) := fun i => by
    have h0 := w010845 (hρ i) hn
    have h1 := (w439130.w966260.w930355.w848758 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (w754557 lead) h0
      (w195569 lead)
    exact w586498 h1 (by nlinarith)
  have hentry : ∀ k, v992012 (4 * (n + 1) ^ 2 + d) (w015405 lead x k) ∧
      v992012 (4 * (n + 1) ^ 2 + d) (w019561 lead x k) := fun k => by
    have hc : v992012 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.v810589 lead ⊕ S.ν) ℤ) := w191211 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 + d := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [w015405, w019561, h, ↓reduceIte]
      exact ⟨w586498 hc (by omega), w586498 (w191211 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [w015405, w019561, h, ↓reduceIte]
      have hm := (w439130.w966260.w930355.w848758 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (w195569 lead k.2.1)
      have ha := (w439130.w966260.w930355.w848758 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (w195569 lead k.1) hm
      exact ⟨w586498 ha (by omega), w586498 (w195569 lead k.2.1) (by omega)⟩
  have w795580 : finrank ℚ F ≤ 4 * (n + 1) ^ 2 + d := by omega
  obtain ⟨a, b, ha, hb, w618899⟩ := w683356 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2 + d) (S.v810589 lead) S.ν (v696134 S) (w297194 lead) (w015405 lead x)
      (w019561 lead x) hsize w099264 hentry F w795580 (x ∘ v710062 lead) (fun s m => v s.1 (v710062 lead m))
      (w427344 x) (w223802 x v) (w476602 hyp hnx) (w548734 hnx) (w943876 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2 + d) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2 + d).trans (w424165 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := w475112 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (w097644 hG n d), fun α => (hs.2.2 α).trans (w097644 hG n d)⟩,
      hx⟩
  · right
    have hf := hfr (fun w => w764696 lead (a w)) (fun w => w764696 lead (b w)) ha hb
    have heq : w439130.V.w449595 (w015344 (w427344 x) (w223802 x v)) (fun I s => w427344 x (I s))
        (fun w => w764696 lead (a w)) (fun w => w764696 lead (b w)) =
        w439130.V.w449595 (S.w105166 lead x v) (S.w794167 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, w485692 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ v710062 lead) l) ≤ n * ∑ b, w485692 S.β x b := by
      calc _ ≤ ∑ _l : S.v810589 lead ⊕ S.ν, ∑ b, w485692 S.β x b :=
            Finset.sum_le_sum fun l _ => w121863 euler hl hyp hnx _
        _ = card (S.v810589 lead ⊕ S.ν) * ∑ b, w485692 S.β x b := by simp
        _ ≤ n * ∑ b, w485692 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast w091544) hT
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 + d : ℕ) : ℝ) + 1))
    have w762077 := w881756 (g := 4 * (n + 1) ^ 2 + d) (Nat.le_add_right _ _) hT
    have hc : ((G (4 * (n + 1) ^ 2 + d) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G' (n + d) := by
      rw [hd]
      exact_mod_cast v159485 hG hn d
    simp only [w439130.V.w402570.rhs]
    push_cast at hf hmono w762077 ⊢
    linarith

end w439130.v262029.w451509.w402570
