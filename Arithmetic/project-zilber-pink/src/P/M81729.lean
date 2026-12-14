import P.M53575

set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix
open W (v699051)
open w581521.Lie (w059037)
def w283632 : Prop := w046856 fun {n} L K _ I => ∀ w206272, ∀ a ∈ I, ∀ h w643958, v212767 L I w206272 a h w643958 → ∀ b ∈ w206272, ∃ x ∈ w219048 L I a, ∀ (m : ℕ)
  (ρ : w295602 n K →ₗ[K] w427199 m K), (∀ u v, ρ (w059037 L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def w058947 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] (ε : w427199 D.n (w564480 l)) w206272, ∀ a ∈ LinearMap.range ε.mulVecLin, ∀ h w643958, ∀ y ∈ D.X,
  v699051 D → (¬ ∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)) → v785893 D ε → v212767 D.L (LinearMap.range ε.mulVecLin) w206272 a h w643958 →
  w985221 D y ε w206272 → Pair D.L (LinearMap.range ε.mulVecLin) a w643958
end w581521.w209888
