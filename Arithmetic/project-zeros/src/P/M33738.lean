module
public import P.M14122
public import P.M66366
public import P.M03574
public import P.M72443

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w270561 {w : w178017} {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (J : w.w514595 sc q a) : (e ▸ J).Y = J.Y := by
  subst e
  rfl

theorem w118575 (f : ℤ → ℕ) (k' : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (k₀ : ℤ) :
    w189047.w321324 (w189047.w225257 fun k => f (k + k₀) - k') h η =
      w189047.w321324 (w189047.w225257 fun k => f k - k') (h * Real.exp (-(k₀ * η))) η := by
  have e1 : (w189047.w225257 fun k => f (k + k₀) - k') = w189047.shift (w189047.w225257 fun k => f k - k') (-k₀) := by
    funext j k
    simp [w189047.shift, w189047.w225257, sub_neg_eq_add]
  have e2 : h * Real.exp (-(k₀ * η)) = h * Real.exp (((-k₀ : ℤ) : ℝ) * η) := by
    push_cast; ring_nf
  rw [e1, e2, w189047.w368757 _ hh hη]

theorem w075593 : ∃ c₄ : ℕ, ∀ (A a₄ : ℝ) (ce cS w430135 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ w430135 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : w178017) (sc sc' : w816080) (h : ℝ) (k₀ : ℤ), v232698 w430135 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc' →
      w864537 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → w695342 w sc' (h * Real.exp (-(k₀ * η))) η cS →
      (∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), w849085 n p → ∀ J : w.w514595 sc q p,
        ∃ J' : w.w514595 sc' q p, J'.Y = J.Y) →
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
      ∀ J : ∀ α : Fin N × Fin n × Fin M',
          w.w514595 sc q (w189047.w321324 (w189047.w225257 fun k => g α.1 (k + k₀) - α.2.1) h η),
        w.w839363 J R D (x ^ (-A)) := by
  obtain ⟨c₀, hS⟩ := w904927.w451604
  refine ⟨c₀, fun A a₄ ce cS w430135 hce w645461 B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS c₀ le_rfl A a₄ ce cS w430135 hce w645461 B
  refine ⟨x₀, fun x hx η hη w018422 n hn hnx w sc sc' h k₀ w978939 hk₀ w324407 hn' hT' hY' w681963 w889606 hSE hSup w513829 q _ w094685 w423175
    r N M' g e₀ w056248 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM w685318 hg w463900 w220735 w609896 w076856 w400209 w401770 w653026 w116903 w122121 hε0 w316566 hD hR st J
    X hX => ?_⟩
  obtain ⟨hlq, w532384, hsup, D₁, R₁, o₁, ε₁, w731726, hR₁, w032394, ⟨s⟩⟩ :=
    hx₀ x hx η hη w018422 n hn hnx w sc sc' h k₀ w978939 hk₀ w324407 hn' hT' hY' w681963 w889606 hSE hSup q w094685 w423175
      r N M' g e₀ w056248 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM w685318 hg w463900 w220735 w609896 w076856 w400209 w401770 w653026 w116903 w122121 hε0 w316566 hD hR st
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith [sc.w487912]) _) w978939.w712866
  have hT := fun α : Fin N × Fin n × Fin M' => w513829 q _ (w532384 α) (J α)
  choose J' hJ' using hT
  let w196975 : ∀ α : Fin N × Fin n × Fin M',
      w.w514595 sc' q ((w189047.w225257 fun k => g α.1 k - α.2.1).w321324 (h * Real.exp (-(k₀ * η))) η) :=
    fun α => w118575 (g α.1) α.2.1 hh hη k₀ ▸ J' α
  have w413049 : ∀ α, (w196975 α).Y = (J α).Y := fun α => (w270561 _ _).trans (hJ' α)
  have key := w904927.w488316 s w889606 hlq hsup w731726 hR₁ w196975 X hX
  have w363308 : w.v377735 J X = w.v377735 w196975 X := by
    unfold w178017.v377735
    congr 1
    funext α
    rw [w413049 α]
  rw [w363308]
  exact w178017.v090508.mono _ key le_rfl le_rfl w032394

end w920300.w665743
