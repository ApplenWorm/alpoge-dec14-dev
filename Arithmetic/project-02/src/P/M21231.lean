import P.M26430
import P.M98169

noncomputable section

namespace w439130.w902588

open IntermediateField w379812
open scoped NNReal

theorem w294266 : w632124 := by
  intro hN hM L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r e b hli w775088 w119982
  have hML := hM L Ω t hb
  have hU := w635776.w704049 w119982
  have w313712 : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1 := by
    intro n hn
    have := hb.char
    simpa using b.2.1 (n : L) (Nat.cast_ne_zero.mpr hn)
  have happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.w492574 γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε := by
    intro s
    obtain ⟨N', -, w551893, w779677⟩ := hML.level N s
    obtain ⟨w, w627839, hw⟩ := (hML.w405995 N b).2.1
    obtain ⟨n, -, -, γ, hn, -, -, w495259, -, w104049, -, -, w866823⟩ := hML.w050328 N N' b w w627839 hw
    have : Normal L⟮t⟯ Ω := { toIsAlgebraic := hb.alg, splits' := fun _ => hb.closed.splits _ }
    have w428092 := (normal_iff_forall_map_le (K := N'.1)).mp w779677.to_normal
      (γ.restrictScalars L⟮t⟯ : Ω →ₐ[L⟮t⟯] Ω)
    exact ⟨N'.1.toSubfield, n, γ, hn, w551893, w495259, fun a ha => w428092 ⟨a, ha, rfl⟩, w104049, w866823⟩
  obtain ⟨g, w469849, -, hgne, w815993⟩ :=
    w120693 N b (ν b) e hU (fun U hUW y hy => w686564 (hN Ω V V b.1) w119982 hUW hy) hli
      (fun γ hγ a => w775088 γ b b hγ a) w313712 happ r le_rfl
  have w107972 : ∀ i, ∃ c : Ω, b.1 c * ν b (∑ j, g i j • e j) = 1 := by
    intro i
    obtain ⟨r', f, hf, w041700⟩ := w119982
    have hmem : ∑ j, g i j • e j ∈ Submodule.span Ω (Set.range f) := by
      rw [hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨a, ha⟩ := w430315.v361618 _ hmem
    have w713276 : (Finset.univ : Finset (Fin r')).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hgne i (by rw [ha]; simp)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ w713276 fun l => b.1 (a l)
    have w789970 : a l ≠ 0 := by
      intro h0
      refine hgne i (hU.eq_zero _ ?_ ?_)
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [ha, w041700, hl, h0, map_zero]
    refine ⟨(a l)⁻¹, ?_⟩
    rw [ha, w041700, hl, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr w789970)]
  choose c hc using w107972
  refine ⟨g, c, w469849, fun a => ?_⟩
  show ν b (∑ i, a i • (c i • ∑ j, g i j • e j)) = _
  have hs : ∑ i, a i • (c i • ∑ j, g i j • e j) = ∑ i, (a i * c i) • ∑ j, g i j • e j := by
    simp only [smul_smul]
  rw [hs, w815993]
  congr 1
  funext i
  rw [map_mul, mul_assoc, hc i, mul_one]

end w439130.w902588
