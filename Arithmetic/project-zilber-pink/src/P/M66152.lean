module
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

theorem w828649 {c c' w482318 : ℕ} {u T E w433707 ℓ : ℝ} (hu0 : 0 ≤ u) (w070823 : u ≤ T) (hT : 4 ≤ T)
    (w076856 : 0 ≤ E) (w460386 : E ≤ T) (w895698 : 0 ≤ w433707) (w957396 : w433707 ≤ T) (w122429 : 0 ≤ ℓ) (w084186 : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ w482318 * E * u ^ c)) * w433707 + u ^ c' * (u ^ 2 * (T ^ w482318 * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ w482318 * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + w482318 + c + 5) := by
  have w404670 : 0 < T := by linarith
  have w762171 : u ^ c' ≤ T ^ c' := pow_le_pow_left₀ hu0 w070823 c'
  have w171211 : u ^ c ≤ T ^ c := pow_le_pow_left₀ hu0 w070823 c
  have w304552 : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu0 w070823 2
  have w991037 : 0 ≤ ℓ ^ c := pow_nonneg w122429 c
  calc _ ≤ 2 * T ^ c' * (T ^ 2 * (T ^ w482318 * T * T ^ c)) * T +
        T ^ c' * (T ^ 2 * (T ^ w482318 * T * T ^ c)) * T + T ^ c' * T * (T * (T ^ w482318 * T * T ^ c)) * T := by
        gcongr
    _ = 4 * T ^ (c' + w482318 + c + 4) := by ring
    _ ≤ T * T ^ (c' + w482318 + c + 4) := mul_le_mul_of_nonneg_right hT (pow_pos w404670 _).le
    _ = T ^ (c' + w482318 + c + 5) := by ring

theorem w221156 {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (w076856 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  have h1 : 2 * (c : ℝ) * u ^ (a + c + 1) ≤ u ^ (a + c + 2) := by
    have := mul_le_mul_of_nonneg_left hu (pow_pos hu0 (a + c + 1)).le
    rw [pow_succ u (a + c + 1)]; linarith
  calc (c : ℝ) * (u * (β * E * u ^ c)) ≤ (c : ℝ) * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (2 * (c : ℝ) * u ^ (a + c + 1)) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left (h1.trans hT) hβ

theorem w217551 {a : ℕ} {u E : ℝ} (hu : 2 ≤ u) (w076856 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) :
    (E * u ^ 2) ^ 2 ≤ u ^ (2 * a + 6) := by
  have hu0 : 0 < u := by linarith
  have h4 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  calc (E * u ^ 2) ^ 2 ≤ (2 * u ^ a * u ^ 2) ^ 2 := by gcongr
    _ = 4 * u ^ (2 * a + 4) := by ring
    _ ≤ u ^ 2 * u ^ (2 * a + 4) := mul_le_mul_of_nonneg_right h4 (pow_pos hu0 _).le
    _ = u ^ (2 * a + 6) := by ring

theorem w248506 {B W M : ℕ} {T u q Y X : ℝ} (w857782 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hY : Y ≤ T ^ B) (w171548 : T ^ (B + W) = u ^ M) (w966046 : 0 ≤ X) (hX : X ≤ T ^ W) : Y * X ≤ q ^ M := by
  calc Y * X ≤ T ^ B * T ^ W := mul_le_mul hY hX w966046 (pow_nonneg (by linarith) _)
    _ = u ^ M := by rw [← pow_add, w171548]
    _ ≤ q ^ M := pow_le_pow_left₀ hu0 hq M

theorem w004665 {B W M k n : ℕ} {T u q Y X : ℝ} (w857782 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (w094685 : 1 ≤ q) (w597482 : 0 ≤ Y) (hY : Y ≤ T ^ B) (w171548 : T ^ (B + W) = u ^ M) (w966046 : 0 ≤ X)
    (hX : X ≤ (T ^ W) ^ (n + 1)) (hk : M * (n + 1) ≤ k) : Y ^ n * X ≤ q ^ k := by
  have w722820 : Y ^ n ≤ (T ^ B) ^ (n + 1) :=
    (pow_le_pow_left₀ w597482 hY n).trans (pow_le_pow_right₀ (one_le_pow₀ w857782) (Nat.le_succ n))
  calc Y ^ n * X ≤ (T ^ B) ^ (n + 1) * (T ^ W) ^ (n + 1) :=
        mul_le_mul w722820 hX w966046 (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = (u ^ M) ^ (n + 1) := by rw [← mul_pow, ← pow_add, w171548]
    _ ≤ (q ^ M) ^ (n + 1) := pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_pow_left₀ hu0 hq M) _
    _ = q ^ (M * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_right₀ w094685 hk

theorem w550297 (ω : v052466) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.v804745 lo Y) (hn : 1 ≤ n)
    (w981415 : n * Real.log Y ≤ T) (hT : 100 ≤ T) (w743664 : T ≤ G) (he : 0 < e) (w251178 : e ≤ 1 / T) (hτ : 0 < τ)
    (w020018 : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : w816080, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, w981415, hT, w743664, he, w251178, hτ, w020018, hΛ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end w883580
