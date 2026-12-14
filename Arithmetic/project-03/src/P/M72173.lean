module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real
open scoped Classical

namespace w403676
variable {Ω α β : Type}

private theorem w967374 (μ : w403676 Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.w987722 E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  unfold w987722
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl

private theorem w995874 (μ : w403676 Ω) (X : Ω → α) :
    μ.w536605 X = -∑ ω ∈ μ.supp, μ.w ω * Real.log (μ.w987722 fun ω' => X ω' = X ω) := by
  unfold w536605
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_image' _ fun i _ => ?_
  have h : ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.w987722 fun ω' => X ω' = X j)) =
      ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.w987722 fun ω' => X ω' = X i)) :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [h, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
  simp only [w987722]
  ring

private theorem w009734 (μ : w403676 Ω) (T : Ω → α) (V : Ω → β) :
    μ.w974530 T V = ∑ ω ∈ μ.supp, μ.w ω * (Real.log (μ.w987722 fun ω' => V ω' = V ω) -
      Real.log (μ.w987722 fun ω' => (T ω', V ω') = (T ω, V ω))) := by
  rw [w974530, w995874, w995874]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem w327217 (μ : w403676 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hE : E ω) : μ.w ω ≤ μ.w987722 E :=
  Finset.single_le_sum (f := μ.w) (fun x _ => hw x) (Finset.mem_filter.2 ⟨hω, hE⟩)

private theorem w749940 (μ : w403676 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.w987722 E ≤ μ.w987722 F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hω).1,
      h ω (Finset.mem_filter.1 hω).1 (Finset.mem_filter.1 hω).2⟩) fun ω _ _ => hw ω

private theorem w931818 (μ : w403676 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hw ω

end w403676

open w403676 in
theorem w678465 : w112746 := by
  intro w947525 Ω α β μ T V E K γ hμ hγ hK hE
  have hw := hμ.1
  have hK0 : 0 ≤ K := (w947525 μ T V V hμ).1.trans hK
  obtain ⟨q, hq⟩ : ∃ q : Ω → ℝ, ∀ ω, q ω = μ.w987722 fun ω' => V ω' = V ω := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Ω → ℝ, ∀ ω, p ω = μ.w987722 fun ω' => (T ω', V ω') = (T ω, V ω) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-2 * K / γ) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  have hwp : ∀ ω ∈ μ.supp, μ.w ω ≤ p ω := fun ω hω => (hp ω) ▸ w327217 μ hw hω rfl
  have hpq : ∀ ω, p ω ≤ q ω := fun ω => by
    rw [hp, hq]
    exact w749940 μ hw fun ω' _ h => (Prod.mk.inj h).2
  have w190203 : ∀ ω, 0 ≤ q ω := fun ω => (hq ω) ▸ w931818 μ hw _
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => (hp ω) ▸ w931818 μ hw _
  have hsum : ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) ≤ K := by
    simpa only [hq, hp, w009734] using hK
  have w220495 : ∀ ω ∈ μ.supp, 0 ≤ μ.w ω * (Real.log (q ω) - Real.log (p ω)) := fun ω hω => by
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    · have hp' : 0 < p ω := h.trans_le (hwp ω hω)
      exact mul_nonneg h.le (sub_nonneg.2 (Real.log_le_log hp' (hpq ω)))
  have w373821 : μ.w987722 (fun ω => ¬ c * q ω ≤ p ω) ≤ γ / 2 := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨ω₁, hω₁, hG₁, hpos₁⟩ : ∃ ω ∈ μ.supp, ¬ c * q ω ≤ p ω ∧ 0 < μ.w ω := by
      by_contra hno
      have : μ.w987722 (fun ω => ¬ c * q ω ≤ p ω) ≤ 0 := by
        rw [w967374]
        refine Finset.sum_nonpos fun ω hω => ?_
        split_ifs with hG
        · exact le_rfl
        · exact not_lt.1 fun hpos => hno ⟨ω, hω, hG, hpos⟩
      linarith
    have hstrict : ∀ ω ∈ μ.supp, ¬ c * q ω ≤ p ω → 0 < μ.w ω →
        2 * K / γ < Real.log (q ω) - Real.log (p ω) := fun ω hω hG hpos => by
      have hp' : 0 < p ω := hpos.trans_le (hwp ω hω)
      have hq' : 0 < q ω := hp'.trans_le (hpq ω)
      have := Real.log_lt_log hp' (not_le.1 hG)
      rw [Real.log_mul hc0.ne' hq'.ne', hc, Real.log_exp] at this
      have e : -2 * K / γ = -(2 * K / γ) := by ring
      linarith
    have w501449 : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) <
        ∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0 := by
      refine Finset.sum_lt_sum (fun ω hω => ?_) ⟨ω₁, hω₁, ?_⟩
      · by_cases hG : c * q ω ≤ p ω
        · simp [hG]
        · rw [ite_eq_left hG, ite_eq_left hG]
          rcases (hw ω).eq_or_lt with h | h
          · simp [← h]
          · exact (mul_lt_mul_of_pos_left (hstrict ω hω hG h) h).le
      · rw [ite_eq_left hG₁, ite_eq_left hG₁]
        exact mul_lt_mul_of_pos_left (hstrict ω₁ hω₁ hG₁ hpos₁) hpos₁
    have hsub : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0) ≤
        ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) := by
      refine Finset.sum_le_sum fun ω hω => ?_
      split_ifs <;> first | exact le_rfl | exact w220495 ω hω
    have hleft : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) =
        μ.w987722 (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      rw [w967374, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    have w182131 : K ≤ μ.w987722 (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      have h2 : 0 ≤ 2 * K / γ := div_nonneg (by linarith) hγ.le
      have h3 : γ / 2 * (2 * K / γ) = K := by field_simp
      have h4 := mul_le_mul_of_nonneg_right hlt.le h2
      linarith
    linarith
  have w936943 : γ / 2 ≤ μ.w987722 (fun ω => E ω ∧ c * q ω ≤ p ω) := by
    have : μ.w987722 E ≤ μ.w987722 (fun ω => E ω ∧ c * q ω ≤ p ω) + μ.w987722 (fun ω => ¬ c * q ω ≤ p ω) := by
      simp only [w967374, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have := hw ω
      by_cases w745764 : E ω <;> by_cases hG : c * q ω ≤ p ω <;> simp [w745764, hG, this]
    linarith
  have w713276 : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : μ.w987722 E = 0 := by simp [w987722, h]
    linarith
  have hmax : ∀ v : β, ∃ x ∈ μ.supp, ∀ x' ∈ μ.supp,
      μ.w987722 (fun ω => E ω ∧ T ω = T x' ∧ V ω = v) ≤ μ.w987722 (fun ω => E ω ∧ T ω = T x ∧ V ω = v) :=
    fun v => Finset.exists_max_image _ _ w713276
  choose x₀ _ hx₀ using hmax
  refine ⟨fun v => T (x₀ v), ?_⟩
  show γ / 2 * Real.exp (-2 * K / γ) ≤ μ.w987722 fun ω => E ω ∧ T ω = T (x₀ (V ω))
  have ha : c * μ.w987722 (fun ω => E ω ∧ c * q ω ≤ p ω) ≤
      ∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0 := by
    rw [w967374, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    by_cases w745764 : E ω
    · by_cases hG : c * q ω ≤ p ω
      · rw [ite_eq_left ⟨w745764, hG⟩, ite_eq_left w745764]
        rcases (hw ω).eq_or_lt with h | h
        · simp [← h]
        · have hq' : 0 < q ω := h.trans_le ((hwp ω hω).trans (hpq ω))
          rw [div_mul_eq_mul_div, le_div_iff₀ hq']
          nlinarith [mul_le_mul_of_nonneg_left hG (hw ω)]
      · rw [ite_eq_right fun e => hG e.2, ite_eq_left w745764, mul_zero]
        exact mul_nonneg (div_nonneg (hw ω) (w190203 ω)) (hp0 ω)
    · rw [ite_eq_right fun e => w745764 e.1, ite_eq_right w745764, mul_zero]
  have hb : (∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0) =
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.w987722 (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') := by
    have lhs : ∀ ω, (if E ω then μ.w ω / q ω * p ω else 0) =
        ∑ ω' ∈ μ.supp, if E ω ∧ T ω' = T ω ∧ V ω' = V ω then μ.w ω / q ω * μ.w ω' else 0 := by
      intro ω
      rw [hp ω, w967374, Finset.mul_sum]
      by_cases w745764 : E ω
      · rw [ite_eq_left w745764]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h : T ω' = T ω ∧ V ω' = V ω
        · rw [ite_eq_left (Prod.ext h.1 h.2), ite_eq_left ⟨w745764, h⟩]
        · rw [ite_eq_right fun e => h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩, ite_eq_right fun e => h e.2, mul_zero]
      · rw [ite_eq_right w745764]
        exact (Finset.sum_eq_zero fun ω' _ => ite_eq_right fun e => w745764 e.1).symm
    have rhs : ∀ ω', μ.w ω' / q ω' * μ.w987722 (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') =
        ∑ ω ∈ μ.supp, if E ω ∧ T ω = T ω' ∧ V ω = V ω' then μ.w ω' / q ω' * μ.w ω else 0 := by
      intro ω'
      rw [w967374, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun ω _ => lhs ω, Finset.sum_congr rfl fun ω' _ => rhs ω', Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : E ω ∧ T ω' = T ω ∧ V ω' = V ω
    · have w985840 : q ω' = q ω := by rw [hq ω', hq ω, h.2.2]
      rw [ite_eq_left h, ite_eq_left   ⟨h.1, h.2.1.symm, h.2.2.symm⟩, w985840]
      ring
    · rw [ite_eq_right h, ite_eq_right fun e => h ⟨e.1, e.2.1.symm, e.2.2.symm⟩]
  have w885290 : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.w987722 (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') ≤
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.w987722 (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') :=
    Finset.sum_le_sum fun ω' w399353 =>
      mul_le_mul_of_nonneg_left (hx₀ (V ω') ω' w399353) (div_nonneg (hw ω') (w190203 ω'))
  have hd : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.w987722 (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') ≤
      μ.w987722 (fun ω => E ω ∧ T ω = T (x₀ (V ω))) := by
    simp only [w967374, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : E ω ∧ T ω = T (x₀ (V ω))
    · rw [ite_eq_left h]
      have w102426 : ∀ ω' ∈ μ.supp,
          μ.w ω' / q ω' * (if E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω' then μ.w ω else 0) =
            μ.w ω / q ω * (if V ω' = V ω then μ.w ω' else 0) := by
        intro ω' _
        by_cases w573381 : V ω = V ω'
        · have w985840 : q ω' = q ω := by rw [hq ω', hq ω, w573381]
          rw [ite_eq_left ⟨h.1, by rw [←   w573381]; exact h.2, w573381⟩, ite_eq_left w573381.symm, w985840]
          ring
        · rw [ite_eq_right fun e => w573381 e.2.2, ite_eq_right fun e => w573381 e.symm, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl w102426, ← Finset.mul_sum, ← w967374, ← hq ω]
      rcases (w190203 ω).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact hw ω
      · rw [div_mul_cancel₀ _ h0.ne']
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun ω' _ => ?_).le
      rw [ite_eq_right, mul_zero]
      rintro ⟨w745764, hT, w573381⟩
      exact h ⟨w745764, by rw [w573381]; exact hT⟩
  calc γ / 2 * Real.exp (-2 * K / γ) = c * (γ / 2) := by rw [hc]; ring
    _ ≤ c * μ.w987722 (fun ω => E ω ∧ c * q ω ≤ p ω) := mul_le_mul_of_nonneg_left w936943 hc0.le
    _ ≤ _ := ha
    _ = _ := hb
    _ ≤ _ := w885290
    _ ≤ _ := hd

end w387988.w898504
