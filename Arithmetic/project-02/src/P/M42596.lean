import P.M30414

noncomputable section

namespace w439130.w893729.Val.w200850

open w902588
open scoped NNReal Classical

theorem w050415 {s : ℕ} (t : Fin s → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m, 0 ≤ m ∧ m < ρ ∧ ∀ ρ', m < ρ' → ρ' ≤ ρ → ∀ l, (t l < ρ' ↔ t l < ρ) := by
  rcases (Finset.univ.filter fun l => t l < ρ).eq_empty_or_nonempty with hS | hS
  · refine ⟨0, le_rfl, hρ, fun ρ' _ h1 l => ⟨fun h => lt_of_lt_of_le h h1, fun h => ?_⟩⟩
    have hl : l ∈ Finset.univ.filter fun l => t l < ρ := by simp [h]
    rw [hS] at hl
    simp at hl
  · obtain ⟨l₀, hl₀, hmax⟩ := (Finset.univ.filter fun l => t l < ρ).exists_max_image t hS
    refine ⟨max 0 (t l₀), le_max_left _ _, max_lt hρ (Finset.mem_filter.1 hl₀).2,
      fun ρ' h0 h1 l => ⟨fun h => lt_of_lt_of_le h h1, fun h => ?_⟩⟩
    exact lt_of_le_of_lt ((hmax l (by simp [h])).trans (le_max_right _ _)) h0

theorem w687354 {F : Set ℝ} (hF : F.Finite) {a ρ : ℝ} (h : a < ρ) : ∃ ρ', a < ρ' ∧ ρ' < ρ ∧ ρ' ∉ F := by
  obtain ⟨x, hx, hxF⟩ := ((Set.Ioo_infinite h).sdiff hF).nonempty
  exact ⟨x, hx.1, hx.2, hxF⟩

end w439130.w893729.Val.w200850

namespace w439130.w893729.Val

open w902588
open scoped NNReal Classical

theorem w299933 : w696285 := by
  intro w105017 w819823 w840653 w512491 k K _ _ _ _ X s b hb β η hη u hfin hlv w831516
  obtain ⟨w022392, -⟩ := w105017 k K X s b hb η hη
  obtain ⟨-, -, -, w286148⟩ := w819823 k K X s b hb η hη
  rw [w286148 u]
  refine w512491 k β s b (fun i => w398963 X (b i) η) u hb.inj w022392 ?_ ?_ hlv w831516
  · intro i j
    rcases eq_or_lt_of_le (zero_le : 0 ≤ β (b i - b j)) with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le_one
    · by_contra hcon
      replace hcon := not_le.1 hcon
      have hρ : (0 : ℝ) < β (b i - b j) := by exact_mod_cast h0
      have hA : 1 < (β (∑ l with β (b l - b i) < β (b i - b j), w398963 X (b l) η) : ℝ) * β (b i - b j) := by
        exact_mod_cast hcon
      have w921895 : (0 : ℝ) < β (∑ l with β (b l - b i) < β (b i - b j), w398963 X (b l) η) := by
        refine lt_of_le_of_ne (NNReal.coe_nonneg _) fun h => ?_
        rw [← h, zero_mul] at hA
        exact absurd hA (by norm_num)
      have hinv : 1 / (β (∑ l with β (b l - b i) < β (b i - b j), w398963 X (b l) η) : ℝ) < β (b i - b j) := by
        rw [div_lt_iff₀ w921895]
        linarith
      obtain ⟨m, hm0, w786804, hm⟩ := w200850.w050415 (fun l => (β (b l - b i) : ℝ)) hρ
      obtain ⟨ρ', h1, h2, h3⟩ := w200850.w687354 (hfin i) (max_lt w786804 hinv)
      have w694965 : 0 < ρ' := hm0.trans_lt ((le_max_left _ _).trans_lt h1)
      have hgs : w648733 (v115716 β) X b 2 η (b i) ρ' < 1 := lt_of_not_ge fun h => h3 ⟨w694965, h⟩
      have key := (w840653 k K X s b hb β η hη (b i) ρ' w694965).1
      have w107372 : (Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ') =
          Finset.univ.filter fun l => β (b l - b i) < β (b i - b j) :=
        Finset.filter_congr fun l _ => (hm ρ' ((le_max_left _ _).trans_lt h1) h2.le l).trans NNReal.coe_lt_coe
      rw [w107372] at key
      have h4 : 1 < ρ' * β (∑ l with β (b l - b i) < β (b i - b j), w398963 X (b l) η) :=
        (div_lt_iff₀ w921895).1 ((le_max_right _ _).trans_lt h1)
      linarith
  · intro i ρ
    rcases le_or_gt ρ 0 with hρ | hρ
    · rw [Finset.sum_eq_zero fun l hl =>
        absurd (Finset.mem_filter.1 hl).2 (not_lt.2 (hρ.trans (NNReal.coe_nonneg _)))]
      simp
    · obtain ⟨m, hm0, w786804, hm⟩ := w200850.w050415 (fun l => (β (b l - b i) : ℝ)) hρ
      obtain ⟨ρ', h1, h2, h3⟩ := w200850.w687354 (hfin i) w786804
      have w694965 : 0 < ρ' := hm0.trans_lt h1
      have hgs : w648733 (v115716 β) X b 2 η (b i) ρ' < 1 := lt_of_not_ge fun h => h3 ⟨w694965, h⟩
      have key := (w840653 k K X s b hb β η hη (b i) ρ' w694965).2
      have w107372 : (Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ') =
          Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ :=
        Finset.filter_congr fun l _ => hm ρ' h1 h2.le l
      rw [w107372] at key
      exact_mod_cast key.trans_lt hgs

end w439130.w893729.Val
