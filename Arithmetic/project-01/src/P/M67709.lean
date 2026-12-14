import P.M02876
import P.M02171

open w341306.w618655
namespace w675311.W

theorem w076159 : v119115 → w087046 → w146744 := fun _ e =>
  ⟨fun σ => (σ * σ + 1) ^ σ, ((e _ _).2 ((e _ _).2 ((e _ _).2 Computable.id Computable.id).2.1 (Computable.const 1)).1 Computable.id).2.2.1,
    fun σ c h _ _ _ _ _ _ G x t => w352017.v044035 σ ((Fintype.card_fin c).trans_le h) G x t⟩
end w675311.W
