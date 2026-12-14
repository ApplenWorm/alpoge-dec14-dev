import P.M20195
import P.M94732
import P.M18772
import P.M79001

open Set Filter Bornology

namespace w439130.w705092.w303889
open w742786

theorem w704035 : w464345 := by
  intro _ e w637352 hgr A γ k φ f a D ω hA hk hφ hf hn hr
  obtain ⟨b, hb⟩ := (e.w474180 A γ k φ f hA hk hφ hf).1
  have w000881 := w058383 e.w474180 hA hk hφ hf
  obtain ⟨hd, hd'⟩ := w637352 A γ k φ f ω hA hk hφ hf
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl := hr.v500185 hk hφ
    simp [w075430, w382262]
  obtain ⟨n, ho⟩ : ∃ n : ℕ, a.1.order = -n := ⟨(-a.1.order).toNat, by have := hA.1 a a.2; omega⟩
  obtain ⟨c, hc, R, hR⟩ := hgr A γ k n φ a hA hk hφ ha ho
  have w619423 : ∀ᶠ T : ℂ in cobounded ℂ, R < ‖T‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  refine ⟨fun h => ⟨(hr.w376664 hk hφ ha ho).2 (lt_of_not_ge fun hle => h.ne ?_),
    hd' a D hr (w336470 hb hk w000881 hr.1 h)⟩, fun h => w991601 hb
      (w699636 hb hk w000881 hn hr.1 fun y => ((hd h.2).2 a D y hr).imp fun _ hQ => hQ.2) ?_⟩
  · obtain ⟨c', hc', hl⟩ := w875550 hc hr.1 hk hle
    refine w472953 hc' ?_
    filter_upwards [hl, w619423, w000881.filter_mono (le_cofinite ℂ)] with T hl hT hcard
    obtain ⟨x, rfl⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hk.ne')
    exact ⟨x, rfl, hl _ (hR x hT).1⟩
  · obtain ⟨C, hu⟩ := w840883 hc ((hr.w376664 hk hφ ha ho).1 h.1)
    refine ⟨k, C, hk, ?_⟩
    filter_upwards [hu, w619423] with T hu hT
    rintro x rfl
    exact hu _ (hR x hT).2

end w439130.w705092.w303889
