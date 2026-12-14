import P.M71333
import P.M71186
import P.M20316

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Height w439130.V.w618655 w615395
open w351061 (ht)
open Fintype (card)

private theorem w266417 (w482950 : w450958) {G : ℕ → ℕ} (hG : w805659.w210951 G) {F σ ν : Type} [Field F]
    [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {R : ν → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (htan : v732650 (v211985 R) x v) {b : ℕ} (l : ν) (hR : v992012 b (R l)) :
    logHeight₁ (x (.inr l)) ≤ G b * (finrank ℚ F + ∑ i, logHeight₁ (x (.inl i))) := by
  have hc : x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
    funext o
    rcases o with _ | s <;> rfl
  have h := hG b F σ (x ∘ .inl) (x (.inr l)) _ (w932011 w482950 hR) (by
    by_contra w264725
    push Not at w264725
    refine htan.2.1 (Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_)
    rw [Matrix.of_apply]
    by_cases hj : l = j
    · subst hj
      rw [show pderiv (Sum.inr l) (v211985 R l) =
          rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
          pderiv_rename (w785180 l) none (R l), aeval_rename, hc]
      exact w211382 w264725
    · rw [w494874 R hj, map_zero]) (by
    rw [w468602, ← hc, ← aeval_rename]
    exact htan.1 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [w351061.ht, Function.comp, ← Finset.sum_div] at h
  rw [div_le_iff₀ hd] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem w632948 (w482950 : w450958) {G E : ℕ → ℕ} (hG : w805659.w210951 G)
    (hE : v819083.w811703 E) : w312125 (fun n β _ => E (w333433 G n β)) fun n β d L =>
      E (w333433 G n β) * (d * (1 + Real.log d) ^ E (w333433 G n β) + L) + d := by
  intro n β σ ν _ _ _ _ R hσ hν hR F _ _ x v htan
  have w578199 := fun l => w266417 w482950 hG htan l (hR l)
  have hg : w333433 G n β = n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β)) := rfl
  have hB : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hcast : (2 : ℝ) ^ β = ((2 ^ β : ℕ) : ℝ) := by push_cast; rfl
  beta_reduce
  rw [hcast]
  generalize w333433 G n β = g at hg ⊢
  generalize G (2 ^ β) = K at hg w578199
  generalize 2 ^ β = B at hν hR hg hB ⊢
  have hBg : n + B ≤ g := by nlinarith [Nat.zero_le (B * (B * K))]
  refine (hE g σ ν (v211985 R) (by rw [Fintype.card_sum]; omega) (fun l => ?_) F x v htan).imp_right
    fun h a b ha hb => (h a b ha hb).trans ?_
  · have h1 : B ≤ 2 ^ 2 ^ g := le_trans (by omega) (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self (n := 2 ^ g)).le)
    exact (w482950 (Option σ) (σ ⊕ ν) _ 0 (R l) 0).2.2.2.2.2.2.2.2.2.1 ((w482950 (Option σ) σ _ _ (R l) 0).1 h1 (hR l)) _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w513829 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => w578199 l
  have w032394 : finrank ℚ F * w906888.v088870 (E g) F =
      E g * (finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ E g + Real.log |(discr F : ℝ)|) := by
    rw [w906888.v088870, w906888.w836812]
    field_simp
  rw [Fintype.sum_sum_type, w032394]
  rw [nsmul_eq_mul, Finset.card_univ] at hsum
  generalize ∑ l, logHeight₁ (x (.inr l)) = J' at hsum ⊢
  generalize ∑ i, logHeight₁ (x (.inl i)) = J at hsum w513829 ⊢
  generalize (finrank ℚ F : ℝ) = d at hsum hd ⊢
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hν' : (card ν : ℝ) ≤ B := by exact_mod_cast hν
  have hg' : (B : ℝ) * (1 + B * K) ≤ g + 1 := by
    have : B * (1 + B * K) ≤ g + 1 := by omega
    exact_mod_cast this
  have h1 : J + J' ≤ (1 + B * K) * (J + d) := by
    have : (card ν : ℝ) * (K * (d + J)) ≤ B * (K * (d + J)) := by gcongr
    nlinarith
  have h2 : 1 / ((g : ℝ) + 1) * (J + J') ≤ 1 / B * (J + d) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (J + J') * B ≤ (1 + B * K) * (J + d) * B := by gcongr
      _ = (J + d) * (B * (1 + B * K)) := by ring
      _ ≤ _ := by gcongr
  have h3 : 1 / (B : ℝ) * d ≤ d := mul_le_of_le_one_left hd.le ((div_le_one (by positivity)).2 hB')
  linarith [mul_add (1 / (B : ℝ)) J d]

end w439130.V.w121505
