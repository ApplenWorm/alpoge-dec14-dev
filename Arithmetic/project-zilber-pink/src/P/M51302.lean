module
public import P.M04735
public import P.M60972
public import P.M52725

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace v052466
variable (ω : v052466)

theorem w987056 {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  exact w469648.w987056 ω h

theorem w953472.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.w953472 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.w953472 ε' Q' := by
  exact w469648.w953472.mono ω h hε hQ

theorem w064037 {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.w953472 0 Q := by
  exact w469648.w064037 ω h

theorem w953472.v873474 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.w953472 ε Q) (h' : ω.w953472 ε' Q') :
    ω.w953472 (ε + ε') fun P => Q P ∧ Q' P := by
  exact w469648.w953472.v873474 ω h h'

theorem w600634 {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.w953472 (ε i) (Q i)) : ω.w953472 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  exact w469648.w600634 ω s ε Q h

theorem w965994 (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {B K : ℝ} (hK : 0 < K)
    (hB : ∑ P ∈ ω.S, f P * Real.log P ≤ B) : ω.w953472 (B / (K * ω.Λ)) fun P => f P < K := by
  classical
  unfold w953472
  have w007448 : 0 < K * ω.Λ := mul_pos hK ω.w077387
  have w463900 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  refine le_trans (Finset.sum_le_sum (g := fun P => f P * Real.log P / (K * ω.Λ)) fun P hP => ?_) ?_
  · rw [Finset.mem_filter] at hP
    have hfK : K ≤ f P := not_lt.mp hP.2
    calc ω.w P ≤ Real.log P / ω.Λ := ω.w719171 P hP.1
      _ = K * Real.log P / (K * ω.Λ) := by field_simp
      _ ≤ f P * Real.log P / (K * ω.Λ) := by gcongr
  · rw [← Finset.sum_div]
    gcongr
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hB
    intro P _ _
    exact mul_nonneg (hf P) (w463900 P)

theorem w953472.exists {ε : ℝ} {Q : Nat.Primes → Prop} (h : ω.w953472 ε Q) (hε : ε < 1) : ∃ P ∈ ω.S, Q P := by
  classical
  by_contra w713276
  push_neg at w713276
  unfold w953472 at h
  rw [Finset.filter_true_of_mem (fun P hP => w713276 P hP), ω.w654244] at h
  linarith

theorem w953472.w348003 {ε B : ℝ} {Q : Nat.Primes → Prop} (h : ω.w953472 ε Q) (hε : ε < 1)
    (g : Nat.Primes → ℝ) (hg : ∀ P, 0 ≤ g P) (hB : ∑ P ∈ ω.S, ω.w P * g P ≤ B) :
    ∃ P ∈ ω.S, Q P ∧ g P ≤ B / (1 - ε) := by
  classical
  by_contra w713276
  push_neg at w713276
  unfold w953472 at h
  have hsplit := Finset.sum_filter_add_sum_filter_not ω.S Q ω.w
  rw [ω.w654244] at hsplit
  have w373821 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε := by convert h
  have w926297 : 1 - ε ≤ ∑ P ∈ ω.S.filter Q, ω.w P := by linarith
  have w243573 : 0 < 1 - ε := by linarith
  have hsub : ∑ P ∈ ω.S.filter Q, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (ω.nonneg P) (hg P)
  rcases lt_or_ge B 0 with hB0 | hB0
  · have : 0 ≤ ∑ P ∈ ω.S, ω.w P * g P := Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)
    linarith
  · obtain ⟨P₀, hP₀, hw₀⟩ : ∃ P ∈ ω.S.filter Q, 0 < ω.w P := by
      by_contra w264725
      push_neg at w264725
      have : ∑ P ∈ ω.S.filter Q, ω.w P ≤ 0 := Finset.sum_nonpos w264725
      linarith
    have hlt : ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) < ∑ P ∈ ω.S.filter Q, ω.w P * g P := by
      apply Finset.sum_lt_sum
      · intro P hP
        rw [Finset.mem_filter] at hP
        exact mul_le_mul_of_nonneg_left (w713276 P hP.1 hP.2).le (ω.nonneg P)
      · refine ⟨P₀, hP₀, ?_⟩
        rw [Finset.mem_filter] at hP₀
        exact mul_lt_mul_of_pos_left (w713276 P₀ hP₀.1 hP₀.2) hw₀
    have hc : B ≤ ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) := by
      rw [← Finset.sum_mul]
      calc B = (1 - ε) * (B / (1 - ε)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right w926297 (div_nonneg hB0 w243573.le)
    linarith

theorem w868299 {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  exact w469648.w868299 ω h

end v052466

theorem w127349 {x : ℝ} (hx : 10 ^ 6 ≤ x) : ∃ ω : v052466,
    ω.S = w139362 x (4 * x) ∧ ω.Λ = ∑ P ∈ w139362 x (4 * x), Real.log P ∧ x ≤ ω.Λ ∧
    (∀ P ∈ ω.S, ω.w P = Real.log P / ω.Λ) ∧ ω.v804745 x (4 * x) ∧
    ∀ (ε : ℝ) (Q : Nat.Primes → Prop), ω.w953472 ε Q ↔ w992336 x (4 * x) ε Q := by
  classical
  set Λ₀ := ∑ P ∈ w139362 x (4 * x), Real.log P with w833291
  have w463900 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hmem : ∀ P : Nat.Primes, P ∈ w139362 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ w791921 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := w791921 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : Λ₀ = ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
      Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  have w749115 : x ≤ Λ₀ := by
    rw [heq]
    exact w883580.w367841.w997750 hx
  have w951818 : 0 < Λ₀ := by linarith
  refine ⟨⟨w139362 x (4 * x), fun P => if P ∈ w139362 x (4 * x) then Real.log P / Λ₀ else 0, Λ₀, w951818,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, w749115, ?_, ?_, ?_⟩
  · intro P hP
    rw [hmem] at hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith [hP.2]
    exact_mod_cast h7
  · intro P
    split_ifs
    · exact div_nonneg (w463900 P) w951818.le
    · exact le_refl 0
  · intro P hP
    rw [if_neg hP]
  · show ∑ P ∈ w139362 x (4 * x), (if P ∈ w139362 x (4 * x) then Real.log P / Λ₀ else 0) = 1
    rw [Finset.sum_ite_of_true (fun P hP => hP), ← Finset.sum_div, ← w833291, div_self w951818.ne']
  · intro P hP
    rw [if_pos hP]
  · intro P hP
    exact if_pos hP
  · intro P hP
    rw [hmem] at hP
    refine ⟨hP.2, ?_⟩
    have h1 : (P : ℕ) ≤ ⌊4 * x⌋₊ := by omega
    have h2 : ((P : ℕ) : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ 4 * x by linarith)
    linarith
  · intro ε Q
    unfold v052466.w953472 w992336
    show ∑ P ∈ (w139362 x (4 * x)).filter (fun P => ¬ Q P),
        (if P ∈ w139362 x (4 * x) then Real.log P / Λ₀ else 0) ≤ ε ↔
      ∑ P ∈ (w139362 x (4 * x)).filter (fun P => ¬ Q P), Real.log P ≤ ε * Λ₀
    rw [Finset.sum_ite_of_true (fun P hP => (Finset.mem_filter.mp hP).1), ← Finset.sum_div,
      div_le_iff₀ w951818]

end w883580
