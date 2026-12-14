import P.M30844
import P.M56581

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w243304
open w933418 (v921748 v088177 w132440 w176095)
open w464112 (w900565 w703714 w319430)
variable (F : ℕ → ℕ) (S : w911996)
def w462100 : Prop := ∀ (D : w063846) R, w224615 D R → ∃ (s : v088177) (l : ℕ) (H : w581521.w692049.w555103 s.N l), ∃ ν 𝒬 E₀, w399838.C.w705984 (F R) s H ν 𝒬 ∧ w704916.w439279 D s E₀
def w481345 : Prop := w576432 S fun _ _ _ _ o m R => w399838.C.w943200 (F R) o m
def w857780 : Prop := w722469 S fun D 𝔱 _ o m x R => ∀ ε, w900565 (S.C D) o m ε → ∃ (s : v088177) (l : ℕ) (H : w581521.w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : w559729) (W : w167885.w128585 D (S.C D) s K), w703714 s H μ ∧ (v721114 s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ w976467 (F R) ∧ w399838.C.w247625 (F R) W) ∧ R.factorial ∣ N₀ ∧
    w976467 R ≤ K ∧ W.w706838 H N₀ ∧ W.w298189 N₀ ∧ W.w528174 o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : v921748 p) r m₀ δ,
      w319430 (S.C D) 𝔱 o m x v K r m₀ δ → W.w022746 N₀ v
def w328428 : Prop := w722469 S fun D 𝔱 _ o m x R => ∀ ε, w900565 (S.C D) o m ε → ∃ (s : v088177) (l : ℕ) (H : w581521.w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : w559729) (𝒢 : Set (w132440 (S.C D) s K N₀)), w703714 s H μ ∧ (v721114 s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ w976467 (F R) ∧ ∀ g ∈ 𝒢, w399838.C.w294455 (F R) g) ∧
    0 < N₀ ∧ R.factorial ∣ N₀ ∧ w976467 R ≤ K ∧ w176095 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : v921748 p) r m₀ δ,
      w319430 (S.C D) 𝔱 o m x v K r m₀ δ → ∃ 𝒜, w933418.w889322 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm

end w399838.M
