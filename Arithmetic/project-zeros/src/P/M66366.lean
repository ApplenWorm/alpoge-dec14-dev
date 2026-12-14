module
public import P.M14122
public import P.M89025
public import P.M72101
public import P.M50680

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743.w904927
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.w665743

def w082586 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS w430135 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ w430135 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : w178017) (sc sc' : w816080) (h : ℝ) (k₀ : ℤ), v232698 w430135 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc' →
      w864537 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → w695342 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ w056248 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → w875043 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ w056248 → (2 : ℝ) ^ w056248 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      w330231 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (w300169 e₀ w056248) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      w992209 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (w300169 e₀ w056248) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', w849085 n ((w189047.w225257 fun k => g α.1 (k + k₀) - α.2.1).w321324 h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.w514595 sc' Q ((w189047.w225257 fun k => g α.1 k - α.2.1).w321324 (h * Real.exp (-(k₀ * η))) η))) ∧
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧
        o₁ + ε₁ * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) + 2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤ x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (v568754 w sc' (h * Real.exp (-(k₀ * η))) η
          (fun α : Fin N × Fin n × Fin M' => w189047.w225257 fun k => g α.1 k - α.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

def w196066 (N r n M' : ℕ) (hr : r ≤ n) :
    (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin (n - r) × Fin M') ≃ Fin N × Fin n × Fin M' where
  toFun := Sum.elim (fun a => (a.1, ⟨a.2.1, by have := a.2.1.2; omega⟩, a.2.2))
    (fun b => (b.1, ⟨r + b.2.1, by have := b.2.1.2; omega⟩, b.2.2))
  invFun := fun c => if hc : (c.2.1 : ℕ) < r then Sum.inl (c.1, ⟨c.2.1, hc⟩, c.2.2)
    else Sum.inr (c.1, ⟨c.2.1 - r, by have := c.2.1.2; omega⟩, c.2.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, j, u⟩)
    · simp [k.2]
    · have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp [hj]
  right_inv := by
    rintro ⟨t, k, u⟩
    by_cases hc : (k : ℕ) < r
    · simp [hc]
    · simp only [hc, dite_false, Sum.elim_inr]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega

theorem w451604 : w082586 := by
  obtain ⟨c₁, hF⟩ := w088437
  obtain ⟨c₂, hM⟩ := w515516
  refine ⟨max c₁ c₂, fun c₄ hc₄ A a₄ ce cS w430135 hce w645461 B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF c₄ (le_of_max_le_left hc₄) A a₄ ce cS w430135 hce w645461 B
  obtain ⟨x₂, hx₂⟩ := hM c₄ (le_of_max_le_right hc₄) A a₄ ce cS w430135 hce w645461 B
  refine ⟨max x₁ x₂, fun x hx η hη w018422 n hn hnx w sc sc' h k₀ w978939 hk₀ w324407 hn' hT' hY' w681963 w889606 hSE hSup q _ w094685
    w423175 r N M' g e₀ w056248 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM w685318 hg w463900 w220735 w609896 w076856 w400209 w401770 w653026 w116903 w122121 hε0 w316566 hD
    hR st => ?_⟩
  obtain ⟨hlq, w532384, w365556, hcell⟩ := hx₁ x (le_of_max_le_left hx) η hη w018422 n hn hnx w sc sc' h k₀ w978939 hk₀ w324407
    hn' hT' hY' w681963 w889606 hSE hSup q w094685 w423175 r N M' g e₀ w056248 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM w685318 hg w463900 w220735
    w609896 w076856 w400209 w401770 w653026 w116903 w122121 hε0 w316566 hD hR st
  obtain ⟨D₁, R₁, o₁, ε₁, w731726, hR₁, hε₁, w032394, ⟨s⟩⟩ := hx₂ x (le_of_max_le_right hx) η hη w018422 n hn hnx w sc sc' h k₀
    w978939 hk₀ w324407 hn' hT' hY' w681963 w889606 hSE hSup q w094685 w423175 r N M' g e₀ w056248 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM w685318 hg
    w463900 w220735 w609896 w076856 w400209 w401770 w653026 w116903 w122121 hε0 w316566 hD hR st
  have w579418 : ∀ (b : Fin N × Fin (n - r) × Fin M') (j : ℕ) (k : ℤ),
      (w189047.w225257 fun k => g (w196066 N r n M' hr (Sum.inr b)).1 k -
        ((w196066 N r n M' hr (Sum.inr b)).2.1 : ℕ)) j k = 0 := by
    intro b j k
    have := hg b.1 k
    show (if j < g b.1 k - (r + (b.2.1 : ℕ)) then (1 : ℝ≥0) else 0) = 0
    rw [if_neg (by omega)]
  refine ⟨hlq, w532384, w365556, D₁, R₁, o₁,
    ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T, w731726, hR₁, w032394, ?_⟩
  exact w020395 (w196066 N r n M' hr)
    (P := fun α : Fin N × Fin n × Fin M' => w189047.w225257 fun k => g α.1 k - α.2.1) w889606 hlq hε₁ w579418
    (fun b => hcell _ (Nat.le_add_right r _)) s

end w920300.w665743.w904927
