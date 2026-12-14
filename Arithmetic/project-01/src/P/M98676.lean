module
public import P.M91289
public import Mathlib.Data.Finsupp.MonomialOrder

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419

theorem w734954 : w872920 := by
  intro L Γ _ _ g v F G a b hF hG
  classical
  refine ⟨fun γ => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_mul]
    exact v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_mul' (hF.1 _) (hG.1 _)
  obtain ⟨α, hα⟩ := hF.2
  obtain ⟨β, hβ⟩ := hG.2
  by_cases ha : a = 0
  · refine ⟨α + β, ?_⟩
    have hF0 : F = 0 := MvPowerSeries.ext fun n => by
      have h := hF.1 n
      rw [ha] at h
      simpa using le_antisymm h zero_le'
    simp [hF0, ha]
  by_cases hb : b = 0
  · refine ⟨α + β, ?_⟩
    have w736210 : G = 0 := MvPowerSeries.ext fun n => by
      have h := hG.1 n
      rw [hb] at h
      simpa using le_antisymm h zero_le'
    simp [w736210, hb]
  let m : MonomialOrder (Fin g) := MonomialOrder.lex
  obtain ⟨α₀, hα₀, w601530⟩ := (InvImage.wf m.toSyn wellFounded_lt).has_min
    {x | v (MvPowerSeries.coeff x F) = a} ⟨α, hα⟩
  obtain ⟨β₀, hβ₀, w430015⟩ := (InvImage.wf m.toSyn wellFounded_lt).has_min
    {x | v (MvPowerSeries.coeff x G) = b} ⟨β, hβ⟩
  have w841385 : ∀ x, m.toSyn x < m.toSyn α₀ → v (MvPowerSeries.coeff x F) < a := fun x hx =>
    lt_of_le_of_ne (hF.1 x) fun h => w601530 x h hx
  have w713233 : ∀ x, m.toSyn x < m.toSyn β₀ → v (MvPowerSeries.coeff x G) < b := fun x hx =>
    lt_of_le_of_ne (hG.1 x) fun h => w430015 x h hx
  have hmem : (α₀, β₀) ∈ Finset.antidiagonal (α₀ + β₀) := Finset.mem_antidiagonal.2 rfl
  refine ⟨α₀ + β₀, ?_⟩
  rw [MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have w137697 : v (MvPowerSeries.coeff α₀ F * MvPowerSeries.coeff β₀ G) = a * b := by
    rw [map_mul]
    exact congrArg₂ (· * ·) hα₀ hβ₀
  have w220781 : v (∑ p ∈ (Finset.antidiagonal (α₀ + β₀)).erase (α₀, β₀),
      MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G) < a * b := by
    refine v.map_sum_lt (mul_ne_zero ha hb) fun p hp => ?_
    obtain ⟨w713276, hp⟩ := Finset.mem_erase.1 hp
    have hsum : m.toSyn p.1 + m.toSyn p.2 = m.toSyn α₀ + m.toSyn β₀ := by
      rw [← map_add, ← map_add, Finset.mem_antidiagonal.1 hp]
    rw [map_mul]
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn α₀) with h | h | h
    · exact (mul_le_mul' le_rfl (hG.1 _)).trans_lt (mul_lt_mul_of_pos_right (w841385 _ h) (zero_lt_iff.2 hb))
    · exfalso
      apply w713276
      have h1 : p.1 = α₀ := m.toSyn.injective h
      have h2 : p.2 = β₀ := by
        have := Finset.mem_antidiagonal.1 hp
        rw [h1] at this
        exact add_left_cancel this
      exact Prod.ext h1 h2
    · have h2 : m.toSyn p.2 < m.toSyn β₀ := by
        by_contra hc
        push_neg at hc
        have := add_lt_add_of_lt_of_le h hc
        rw [hsum] at this
        exact lt_irrefl _ this
      exact (mul_le_mul' (hF.1 _) le_rfl).trans_lt (mul_lt_mul_of_pos_left (w713233 _ h2) (zero_lt_iff.2 ha))
  rw [← w137697] at w220781 ⊢
  exact v.map_add_eq_of_lt_left w220781

end w439130.w611278.w681870.w046419
