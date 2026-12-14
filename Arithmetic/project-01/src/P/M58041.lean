import P.M49271
import P.M12909

noncomputable section
namespace w439130.w906888.w487073.w451509
open w313156 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.v878938 System
open w439130.V.w618655.w798481.w335817
open Fintype (card)

namespace w065694

theorem w266498 (hT : w249830) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * v088870 (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * v088870 (G' n) F := by
  obtain ⟨-, hmono, w112245, -, hmul⟩ := hT F
  have w762611 : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ v088870 (G (4 * (n + 1) ^ 2)) F :=
    (w112245 _).trans (hmono _ _ (hG.1.1 w762611))
  have h2 : ((2 : ℕ) : ℝ) * v088870 (G (4 * (n + 1) ^ 2)) F ≤ v088870 (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (w205599 hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := v022012 hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have w911673 := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end w065694

open w065694 in
theorem w942175 : w065694 := by
  intro hT euler G G' hG quot w683356 w475112 S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have w091544 : card (S.v810589 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ w868765).trans hn
  have hsize : card (S.v810589 lead ⊕ S.ν) + card (v696134 S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (v696134 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [v696134, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have w099264 : ∀ i, v992012 (4 * (n + 1) ^ 2) (w297194 lead i) := fun i => by
    have h0 := w010845 (hρ i) hn
    have h1 := (w439130.w966260.w930355.w848758 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (w754557 lead) h0
      (w195569 lead)
    exact w586498 h1 (by nlinarith)
  have hentry : ∀ k, v992012 (4 * (n + 1) ^ 2) (w015405 lead x k) ∧
      v992012 (4 * (n + 1) ^ 2) (w019561 lead x k) := fun k => by
    have hc : v992012 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.v810589 lead ⊕ S.ν) ℤ) := w191211 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [w015405, w019561, h, ↓reduceIte]
      exact ⟨w586498 hc (by omega), w586498 (w191211 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [w015405, w019561, h, ↓reduceIte]
      have hm := (w439130.w966260.w930355.w848758 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (w195569 lead k.2.1)
      have ha := (w439130.w966260.w930355.w848758 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (w195569 lead k.1) hm
      exact ⟨w586498 ha (by omega), w586498 (w195569 lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, w618899⟩ := w683356 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.v810589 lead) S.ν (v696134 S) (w297194 lead) (w015405 lead x) (w019561 lead x)
      hsize w099264 hentry F (x ∘ v710062 lead) (fun s m => v s.1 (v710062 lead m)) (w427344 x) (w223802 x v)
      (w476602 hyp hnx) (w548734 hnx) (w943876 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (w424165 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := w475112 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (v022012 hG n), fun α => (hs.2.2 α).trans (v022012 hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => w764696 lead (a w)) (fun w => w764696 lead (b w)) ha hb
    have heq : w449595 (w015344 (w427344 x) (w223802 x v)) (fun I s => w427344 x (I s))
        (fun w => w764696 lead (a w)) (fun w => w764696 lead (b w)) =
        w449595 (S.w105166 lead x v) (S.w794167 lead x) a b :=
      rfl
    rw [heq] at hf
    have w404670 : 0 ≤ ∑ b, w485692 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ v710062 lead) l) ≤ n * ∑ b, w485692 S.β x b := by
      calc _ ≤ ∑ _l : S.v810589 lead ⊕ S.ν, ∑ b, w485692 S.β x b :=
            Finset.sum_le_sum fun l _ => w121863 euler hl hyp hnx _
        _ = card (S.v810589 lead ⊕ S.ν) * ∑ b, w485692 S.β x b := by simp
        _ ≤ n * ∑ b, w485692 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast w091544) w404670
    have w762077 : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, w485692 S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, w485692 S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have w032394 := w266498 hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
