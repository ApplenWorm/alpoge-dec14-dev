module
public import P.M34069
public import P.M91130
public import P.M35065
public import P.M26100
public import P.M06661
public import P.M86618
public import P.M52190

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v599355

open Classical

theorem w663268 (hH : w883580.w416668) (hT : v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ w328809 : ℝ, 0 < w328809 ∧ ∀ w153377 : ℝ,
    ∃ C C' : ℝ, w153377 ≤ C ∧ 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (w153377 + 2 * w328809) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (w : w178017) (sc : w816080) (h U : ℝ), w665743.w864537 ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w737879 w sc h η β n (Fin ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ × Fin N) (2 ^ eq) (2 ^ eq₁)
        (w102161 η n) ⌊Real.log ((n : ℝ) ^ (-w328809)) / η⌋
        (C' * h * Fintype.card (w122754 ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (w122754 ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (w122754 ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨w269188, hW⟩ := w454235 hH hT
  refine ⟨max w269188 20, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨w328809, w186227, hW⟩ := hW ce (le_trans (le_max_left _ _) hce) C₀ β hC₀ hβ hβ'
  refine ⟨w328809, w186227, fun w153377 => ?_⟩
  obtain ⟨C, w915899, w084730, w436837⟩ := choice w328809 w186227 w153377
  obtain ⟨C', hC', hW⟩ := hW w915899
  refine ⟨C, C', w084730, hC', fun ϑ A w370961 => ?_⟩
  obtain ⟨h₀, hh₀, C₁, K, c₀, hW⟩ := hW ϑ A w370961
  refine ⟨h₀, hh₀, fun a => ?_⟩
  obtain ⟨a', c, -, w436837⟩ := w436837 ϑ h₀ a w370961 hh₀ C₁ K c₀
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, w436837⟩ := w436837 ce (le_trans (le_max_right _ _) hce) B
  obtain ⟨x₁, hW⟩ := hW B
  refine ⟨max x₀ x₁, fun x hx η hη₁ hη₂ n hn₁ hn₂ => ?_⟩
  obtain ⟨N, eq, eq₁, hN₁, w984532, heq, w221230, w549954, w436837⟩ :=
    w436837 x (le_trans (le_max_left _ _) hx) η hη₁ hη₂ n hn₁ hn₂
  refine ⟨N, eq, eq₁, hN₁, w984532, heq, w221230, w549954, fun w sc h U hS hn₃ hn₄ hU₁ hU₂ => ?_⟩
  obtain ⟨Θ, kl, w202795, w625294, R, W, hSt, w719298, hR, w271105, hq₁, hq, w879549, w556780, hY, hK₁, hK₂⟩ :=
    w436837 sc h hS hn₃ hn₄
  exact hW x w sc h η _ Θ U n _ kl w202795 w625294 R W N (2 ^ eq) (2 ^ eq₁) (le_trans (le_max_right _ _) hx) hSt rfl
    hn₁ hn₂ hn₃ hn₄ hη₂ w719298 hR w271105 hq₁ hq w879549 w556780 hY hU₁ hU₂ hN₁ hK₁ hK₂

end w920300.Base
