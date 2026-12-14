module
public import P.M68802

@[expose] public section

noncomputable section
namespace w439130.v875870.w507369
open NumberField Module TopologicalSpace w667230

private theorem w654958 {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

theorem w973086 (hW : w629347) (hU : w064737) (hS : w666764)
    (h : w597841) : w249937 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, w901225, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, w512847, w521983, w733793⟩ := w063221 hU D Z₀ w901225
  refine ⟨Z, w512847, fun S w988597 w627752 w053395 w194647 w970660 w403622 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H w988597 w053395 (fun _ => w627752) w194647 w403622 (fun _ => w970660)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hr P hP => ?_⟩
  have hfin := hW k V D w627752 w970660 F P fun hx => hP (w733793 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    w654958 (n := fun w : w877358 F => w.w370835) hfin w735406
      (fun w => ∃ v ∈ S, w.v367619 v) (fun w => ∀ v ∈ S, ¬ w.v367619 v) fun w => by simp
  have hT := hC₀ F hr P (fun hx => hP (w521983 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => w627752 F P w - w.w370835)] at hT
  have w663631 := hC F T₁ hT₁
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have w922764 : (∑ w ∈ T₁, w.w370835) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _)
      (w663631.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  change w988597.v319926 P + (∑ᶠ w, w627752 F P w) / finrank k F ≤
    (∑ᶠ (w : w877358 F) (_ : ∀ v ∈ S, ¬ w.v367619 v), min (w627752 F P w) w.w370835) / finrank k F +
      w810027 k F + ε * w053395.v319926 P + (C₀ + max C 0)
  linarith

end w439130.v875870.w507369
