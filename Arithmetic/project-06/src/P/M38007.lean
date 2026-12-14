module
public import P.M12944

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)

def w972198 : Prop := 𝒢.v752461 a X L J f ∧ LinearIndependent ℚ (𝒢.w581994 𝒢.D f).row ∧ 𝒢.v185676 X L v u ∧
  v116952 (Submodule.span 𝒢.K (Set.range v))

def w979768 (G : ℝ) : Prop := w950587 (𝒢.z.val ∘ f) (𝒢.w581994 v f) (𝒢.w581994 u f) G

def w248512 : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), w693344 v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.w799124 X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ w779523 a y (f ∘ I) f

def w430408 (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.v752461 a X L J (Sum.elim f f') ∧
  w004977 (𝒢.z.val ∘ Sum.elim f f') (𝒢.w581994 v (Sum.elim f f')) (Real.exp Λ)
end Germ

def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)

def v490912 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (w353121 (w314825 r (up r (up r a)) ^ 4) 13 * v490912 r (up r (up r a))) ^ (2 * r + 6)

def w147087 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.w262278 a' X L (L + w353121 a' 7) J → 𝒢.w972198 a X L J f v u →
    𝒢.w430408 a' X (L + w353121 a' 7) J f v (J / k) ∨ 𝒢.w248512 a' X (L + w353121 a' 7) J f v

def w501200 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  w314825 r a ^ 4 ≤ a' → 𝒢.w262278 a' X L (w353121 a' 11 * L) J → 𝒢.w972198 a X L J f v u →
  𝒢.w248512 a X L J f v → ¬ 𝒢.w979768 f v u (2 * J / k)

def w472075 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → w353121 a' 10 ≤ A → 𝒢.w262278 a' X L (A ^ (2 * r + 3) * L) J → 𝒢.w972198 a X L J f v u → 0 ≤ G →
  𝒢.w979768 f v u G → -J ≤ Λ → w004977 (𝒢.z.val ∘ f) (𝒢.w581994 v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.w262278 a' X' L' (A * L') J ∧ 𝒢'.w972198 a' X' L' J f' v' u' ∧
        𝒢'.w979768 f' v' u' (G + min Λ (r * Λ) - 2 * J / k)

def w275458 : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.w262278 a X L (v490912 n a * L) J → 𝒢.w972198 a X L J f v u → ¬ 𝒢.w979768 f v u ((n + 2) ^ 2 * J / k)

def w237312 : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.w262278 a X L (v490912 (s + 1) a * L) J → 𝒢.v752461 a X L J f → LinearIndependent ℚ (𝒢.w581994 𝒢.D f).row →
    w654520 (𝒢.z.val ∘ f) (𝒢.w581994 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))

def w967228 : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ w314825 r a ∧
    w314825 r a ≤ w314825 r' a' ∧ 0 < v490912 r a ∧ v490912 r a ≤ v490912 r' a') ∧
  ∀ r a, v490912 r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))

def w443164 : Prop := v131027.w110534 → w638648 → w311652 → w573378 → w017817 → w397723 →
  w967228 → w882967 → v477383 → w501200
def w188597 : Prop := w702182 → w311652 → w967228 → w147087 → w501200 → w472075 → w275458
def w714467 : Prop := w702182 → w870039 → w311652 → w967228 → w472075 → w275458 → w237312

end w439130.V.w121505
