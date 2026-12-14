import P.M67535
import P.M77710
import P.M04800
import P.M00047

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w662967 : w443776 := by
  intro A γ k φ f hA hk hφ hf
  obtain ⟨n, b, -, hb⟩ := w288669 hA hk hφ hf
  obtain ⟨c, hc⟩ := hb.w293207 hk hφ hf
  exact ⟨⟨b, hb⟩, ⟨c, hc, fun c' hc' => w583536 hφ hf hc' hc⟩, hb.w181864, fun d u hu =>
    ⟨w878143 hk hφ hf hu, fun T => ⟨w874483 hk u T, w626644 hk u T, hb.w103217 hk hφ hf hu⟩⟩⟩

end w439130.w705092.w742786
