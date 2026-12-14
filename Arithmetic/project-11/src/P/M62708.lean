import P.M62208
import P.M79326

section

noncomputable section
namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 MvPolynomial
open w439130.V.w704960 (w578634 w385166)
open Fintype (card)

namespace w962745

theorem w340111 {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    w578634 e (v - v') f = w578634 e v f - w578634 e v' f := by
  simp [w578634, sub_mul, Finset.sum_sub_distrib]

theorem w704269 {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : w385166 M e v f) (h0 : aeval e f = 0) : w578634 e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem w700842 {c ρ : ℕ} {η L w763331 A w160042 : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |w763331| ≤ |w160042|) (h2 : |L - w763331| ≤ 2 * ρ * |A - w160042|) (h3 : |A - w160042| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have w653026 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have w549761 : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 w653026
  have w072413 := abs_nonneg A
  have w932457 : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have w355243 : η * |A| ≤ |A| / 4 := by nlinarith
  have w361721 : |w160042| ≤ |A| + |A - w160042| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - w160042)], by
        linarith [le_abs_self A, neg_abs_le (A - w160042)]⟩
  have w257914 : |L| ≤ |w763331| + |L - w763331| :=
    abs_le.2 ⟨by linarith [neg_abs_le w763331, neg_abs_le (L - w763331)], by
        linarith [le_abs_self w763331, le_abs_self (L - w763331)]⟩
  have w623877 : 4 * (c * |w763331|) ≤ |A| + |A| / 4 := by linarith
  have w522194 : c * |L - w763331| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - w763331| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have w916902 := mul_le_mul_of_nonneg_left w257914 (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end w962745

theorem w901029 : w962745 := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη w315002 w752278
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have w076243 : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) w076243⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    w578634 y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', w713276, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have w546845 : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      w578634 y d (rename (Prod.mk j) f) = w578634 (e j) (fun l => d (j, l)) f := by
    intro j f; rw [w179356.w564534.w953648 (Prod.mk_right_injective j)]; rfl
  have w579418 : ∀ p, aeval y (w286443 k ξ p) = 0 → w578634 y d (w286443 k ξ p) = 0 :=
    fun p h0 => w962745.w704269 (hsym p).1 h0
  have hdiff : ∀ p, |w578634 y d (w286443 k ξ p)| ≤
      2 * ρ * |aeval y (w286443 k ξ p)| := by
    intro p
    by_cases h0 : aeval y (w286443 k ξ p) = 0
    · rw [w579418 p h0, h0]; simp
    · obtain ⟨w747348, w583709⟩ := (hsym p).2 h0
      rw [hd, w962745.w340111]
      calc |w578634 y v (w286443 k ξ p) - w578634 y v' (w286443 k ξ p)|
          ≤ |w578634 y v (w286443 k ξ p)| + |w578634 y v' (w286443 k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (w286443 k ξ p)| := by linarith
  have w817746 : ∀ i, 4 * c * |w578634 y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : w286443 k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [w579418 _ h0, h0]; simp
    · obtain ⟨w747348, w583709⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at w747348 w583709
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |w578634 y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |w578634 y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have w337904 := w179356.w564534.w058135 (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v w747348) (hr v' w583709)
            (congrArg Fin.val hidx)
      have hLr : w578634 y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, w962745.w340111, mul_sub]
        show _ = aeval y f * (w578634 y v f / aeval y f) - aeval y f * (w578634 y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |w578634 (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := w817746 i
      rw [w546845, hA] at h
      have : (c : ℚ) * |w578634 (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |w578634 (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (w578634 (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := w817746 i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : w286443 k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, w179356.w564534.w318688, map_sub, w546845, w546845, hA, hA] at h2
      rw [w546845, hA] at h1
      have h3 := w752278 j i
      generalize w578634 (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize w578634 (e none) (fun l => d (none, l)) (ξ i) = w763331 at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = w160042 at h1 h2 h3
      have w860464 : 4 * (c : ℝ) * |(w763331 : ℝ)| ≤ |(w160042 : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - w763331| ≤ 2 * ρ * |(A : ℝ) - w160042| := by exact_mod_cast h2
      have w977972 : |(A : ℝ) - w160042| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := w962745.w700842 hc hρ hη w860464 h2' w977972
      exact_mod_cast this
  have w150941 : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply w315002 j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : w286443 k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, w546845, hA] at h
    exact h
  exact w713276 (sub_eq_zero.1 (funext fun l => congrFun (w150941 l.1) l.2))

end w403962.w179356.v298554
