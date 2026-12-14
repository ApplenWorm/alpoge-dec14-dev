module
public import P.M90486
public import P.M97994
public import P.M52527
public import P.M31476
public import P.M64883

@[expose] public section

namespace w439130.w966260.v534810
open w439130.w966260.Core w439130.w966260.w930355 w439130.w966260.w930355.w003757

def w491716 (b : ℕ) : ℕ := (3 * w353694 b + 2) * (b + 1) ^ (b + 1) + 2 * w353694 b + (b + 1) * b + 2 * b + 1

theorem v992012.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : v992012 g P) (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w596923.mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h : w596923 g q) (hg : g ≤ g') :
    w596923 g' q :=
  ⟨h.1.trans hg, fun k => (h.2 k).mono hg⟩

theorem w674945.mono {γ Φ B : Type} {s : ℕ} {𝓜 : v827334 γ s Φ B} {g g' : ℕ} (h : w674945 g 𝓜) (hg : g ≤ g') :
    w674945 g' 𝓜 :=
  ⟨h.1.mono hg, h.2.1.mono hg, fun f => (h.2.2.1 f).mono hg, fun f => (h.2.2.2.1 f).mono hg,
    fun β => (h.2.2.2.2 β).mono hg⟩

theorem w689006 (Φ B : Type) [Fintype Φ] [Fintype B] {s b N : ℕ} (hs : s ≤ b) (hΦ : Fintype.card Φ ≤ N)
    (hB : Fintype.card B ≤ N) : Fintype.card (v115311 Φ B s b) ≤ (3 * N + 2) * (b + 1) ^ (b + 1) := by
  have hp : (b + 1) ^ (s + 1) ≤ (b + 1) ^ (b + 1) := Nat.pow_le_pow_right b.succ_pos (Nat.succ_le_succ hs)
  have hc : Fintype.card (v115311 Φ B s b) = (2 + Fintype.card Φ * 2 + Fintype.card B) * (b + 1) ^ (s + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    ring
  rw [hc]
  exact Nat.mul_le_mul (by omega) hp

theorem w250979 : w315431 w491716 := by
  intro w927159 w668957 hV d G w009056 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs w361782 hdb hX w387345 w513829 hat ht hw hsum
  obtain ⟨𝒢, -, w700477, cover⟩ := w779090 (w747716 d s S) S s b
  obtain ⟨𝓖, w890175, c, w217862, hc⟩ := cover X 𝓜 w387345
  have w718680 : s ≤ b := w361782.trans hdb
  have hΦ : Fintype.card (w747716 d s S) ≤ w353694 b := w310576 hdb w718680 S
  have hB : Fintype.card S ≤ w353694 b :=
    (Fintype.card_le_of_injective (fun β' : S => (w787979 β' 0 : w747716 d s S))
      fun _ _ h => by simpa [w787979] using h).trans hΦ
  have hγ := w689006 (w747716 d s S) S w718680 hΦ hB
  have h₁ : (s + 1) * b ≤ (b + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ w718680)
  have h₂ : (b + 1) * b = b ^ 2 + b := by ring
  have h₃ : (3 * w353694 b + 2) * (b + 1) ^ (b + 1) + 2 * w353694 b + (b + 1) * b + 2 * b + 1 = w491716 b := rfl
  generalize (3 * w353694 b + 2) * (b + 1) ^ (b + 1) = A at hγ h₃
  have h₄ : (s + 1) * b + 1 ≤ w491716 b := by linarith [Nat.zero_le A, Nat.zero_le (w353694 b)]
  have h₅ : b ^ 2 + 1 ≤ w491716 b := by linarith [Nat.zero_le A, Nat.zero_le (w353694 b)]
  have w552858 := hV _ _ _ s 𝓖 b (w491716 b) m hs (hs.trans_le w718680) (by linarith [Nat.zero_le ((b + 1) * b)])
    ((w700477 𝓖 w890175).mono h₄)
  have hN : 2 * (w668957 (w491716 b) m + w668957 (w491716 b) m * b ^ 2) ≤ 2 * w509768 w491716 w668957 b m :=
    Nat.mul_le_mul_left 2 <|
      calc w668957 (w491716 b) m + w668957 (w491716 b) m * b ^ 2 = w668957 (w491716 b) m * (b ^ 2 + 1) := by ring
        _ ≤ (w668957 (w491716 b) m + 1) * w491716 b := Nat.mul_le_mul (Nat.le_succ _) h₅
  obtain ⟨H, H0, w357067, w891873⟩ := w468526.w564508 w622510 w217862 hc hX w552858 hN w513829 hat ht hw hsum
  exact ⟨H, H0, ⟨w357067.1.trans (w009056 b), w357067.2⟩, w891873⟩

end w439130.w966260.v534810
