import P.M75211

noncomputable section
namespace w439130.w906888.w042895.v999155
open w439130.w906888

theorem w728226 (hE : w299028) (hR : w944542) (hF : w564528) : w072961 := by
  intro F _ _ q r K G H a b hr hG hH hc hb w573381 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb w573381 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end w439130.w906888.w042895.v999155
