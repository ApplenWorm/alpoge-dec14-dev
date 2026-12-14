import P.M98278

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w216836 : w850705 := by
  intro w733344 dl w059037 A γ k d φ f u hA hk ⟨hφ, hf, he, hD⟩
  obtain ⟨B, γ', -, i, hγ, hn, hiff⟩ := (w733344.2 A γ hA).2.2.2
  obtain ⟨D', η, hD', hd', hη, hmul, -, hmem⟩ := dl.w643513 hA hγ i hk hφ hf (w714236 _) hD
  have hnormal : IsIntegrallyClosed A → u.v645707 := fun h β =>
    let ⟨hb, hm, _⟩ := w059037 A γ k d φ f u _ β hA hk hφ hf he h hD
    ⟨_, hb, hm⟩
  have hunit : IsUnit η → IsIntegrallyClosed A := fun h => hiff.2 (le_antisymm (fun y hy => by
    simpa only [hη.eq_one_of_isUnit h, map_one, one_mul] using hmem y hy) i)
  refine ⟨⟨fun h => hunit ?_, hnormal⟩, fun h => ⟨hnormal (hunit (h.squarefree η ⟨D', by rw [hmul]; ring⟩)), h⟩,
    fun h hc => ⟨hnormal h, ?_⟩⟩
  · by_contra hu
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root η fun e => hu (isUnit_iff_degree_eq_zero.2 e)
    obtain ⟨n, h₂, h₃⟩ := h β
    obtain ⟨hb, hm, -⟩ := w059037 B γ' k d _ _ u D' β hγ hk hφ hf (w120058 i he) hn hd'
    have w713276 : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
    rw [hmul, pow_two, rootMultiplicity_mul w713276, rootMultiplicity_mul (right_ne_zero_of_mul w713276),
      w553794 h₂ hb] at h₃
    have := (rootMultiplicity_pos hη.ne_zero).2 hβ
    omega
  · classical
    refine (nodup_roots_iff_of_splits (w714236 _).ne_zero (IsAlgClosed.splits _)).1
      (Multiset.nodup_iff_count_le_one.2 fun β => ?_)
    obtain ⟨-, hm, -⟩ := w059037 A γ k d φ f u _ β hA hk hφ hf he h hD
    have := hc β
    rw [count_roots]
    omega

end w439130.w705092.w742786
