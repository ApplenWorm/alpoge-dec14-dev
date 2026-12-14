import P.M53534

noncomputable section
namespace w439130.w197636
open NumberField Module w439130.V.w618655 w439130.V.w121505 w439130.v875870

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

private theorem w154101 (hL : w110534) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (x : Fin (q + 1) → F) (c : w877358 F → Fin (q + 1)) :
    (fun w : w877358 F => -Real.log (w.norm (x (c w)))).support.Finite := by
  refine (Set.finite_iUnion fun i : Fin (q + 1) =>
    (show {w : w877358 F | x i ≠ 0 ∧ w.norm (x i) ≠ 1}.Finite from ?_)).subset ?_
  · by_cases hx : x i = 0
    · simp [hx]
    · exact ((hL F).2.2.1 (x i) hx).1.subset fun w hw => hw.2
  · intro w hw
    rw [Function.mem_support, neg_ne_zero, Real.log_ne_zero] at hw
    refine Set.mem_iUnion.2 ⟨c w, fun h0 => hw.1 ?_, hw.2.1⟩
    rw [h0]
    exact ((hL F).1 w 0 0).2.2.2.1.2 rfl

theorem w661029 : w245246 := by
  intro hL e err hA g j k _ _ V q s 𝒜 K D A φ κ h a m σ hS hK hφ hκ hD hh w914168 hm hσ ha F _ _ _ P hP
  refine (hA g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ w914168 hm hσ ha F P hP).imp id fun H c S hc => ?_
  have hn : ∀ w : w877358 F, 0 ≤ w.w370835 := fun w => ((hL F).2.1 w 1 1).2.2.1
  have hfin := w154101 hL (fun i => P.v080867 (h i)) c
  obtain ⟨T₁, T, hT₁, hle⟩ := w654958 (n := fun w : w877358 F => w.w370835) hfin hn
    (fun w => w ∈ S) (fun w => w ∉ S) fun w => Iff.rfl
  have hT := H c T (fun _ => D) (fun w => h (c w.1)) hc fun w => ⟨hD, hh _⟩
  simp only [Finset.sum_coe_sort T (fun w => -Real.log (w.norm (P.v080867 (h (c w)))) - w.w370835)] at hT
  have hS₁ : ∑ w ∈ T₁, w.w370835 ≤ ∑ w ∈ S, w.w370835 :=
    Finset.sum_le_sum_of_subset_of_nonneg hT₁ fun w _ _ => hn w
  linarith

end w439130.w197636
