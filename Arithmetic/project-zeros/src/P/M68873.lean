module
public import P.M26065
public import P.M86618
public import P.M52190
import P.M02455
import P.M13136
import P.M73375

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

def w034033 : Prop := ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (Q q₁ : ℕ) (_ : NeZero Q) (_ : NeZero q₁) (ξ : w889322 w (∀ _ : Unit × Fin (m + 1), ZMod Q))
      (y : w889322 w (∀ _ : Unit × Fin (m + 1), ZMod q₁)) (τ' δ ε o Z : ℝ),
      100 ≤ Z ∧ Z ^ 1000000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ Z ∧ sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ ∧
      0 < τ' ∧ τ' ≤ sc.τ ∧ 10 * sc.Y ^ sc.n ≤ τ' * q₁ ∧ Real.log q₁ ≤ Z ∧
      (q₁ : ℝ) ≤ τ' * Q ∧ Real.log Q ≤ Z ∧
      ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z ∧ (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z ∧
      Le w961946 ξ (w889322.w883630 (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 ((5 * r - k : ℕ) : ℝ≥0)) y) δ ∧
      o ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ v477383.v542217 ξ (sc.G ^ 5) (sc.G ^ 31) o ∧ v477383.v542217 y (sc.G ^ 5) (sc.G ^ 31) o ∧
      v922859 sc τ' ξ (w967363 sc.n ϖ m k g f) ε ∧
      v922859 sc τ' y (fun P E => if h : 7 ≤ (P : ℕ) then w883580.Cone.v896483 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else 0) ε ∧
      2 * ε + w648824.v670591 sc 6 ≤ Θ ^ (-(A : ℝ)) ∧ δ + 4 * ε + 4 * o + w648824.v670591 sc 6 ≤ Θ ^ (-(A : ℝ))

theorem w837730 (w359813 : w034033) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.w953472 (Θ ^ (-(A : ℝ))) fun P =>
        w838105 (Θ ^ (-(A : ℝ))) (w967363 sc.n ϖ m k g f P) (w221593 (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  obtain ⟨c₀, w359813⟩ := w359813
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c, hc⟩ := w359813 ce hce A
  refine ⟨C, c, ?_⟩
  intro w sc g hR w040182 hG w889606 w528228 he Θ r m k hm w062960 hrn w156941 hΘ w671688 w981415 hβ hη ϖ i₀ hi₀ w339800 hϖ f hf hft
  obtain ⟨Q, q₁, _, _, ξ, y, τ', δ, ε, o, Z, w512847, hZT, w650669, hΛ, hτ, w925897, w094685, w395500, hQ, w497336, hθ, w617200, hle, ho,
    w448493, hyR, hξ, hy, w316566, hε2⟩ := hc w sc g hR w040182 hG w889606 w528228 he Θ r m k hm w062960 hrn w156941 hΘ w671688 w981415 hβ hη ϖ i₀
      hi₀ w339800 hϖ f hf hft
  have hmn' : m ≤ sc.n := by omega
  have w813229 := fun P => w456076 (w := w) sc.n ϖ m k g hf P
  have w716559 := fun P => w624780 (w := w) sc.n m hmn' g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P
  have hD := w524132.w766404 (σ := Unit × Fin (m + 1)) (Q := fun _ => Q) (q := fun _ => q₁) w889606 he hΛ w512847 hZT
    w650669 hτ w925897 w617200 (fun _ => w094685) (fun _ => w395500) (fun _ => hQ) (fun _ => w497336) _ hθ hle ho w448493 hyR w813229 w716559 hξ hy
  have w921895 : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hmn : m ≤ sc.n := by omega
  unfold v052466.w953472 at hD ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) (hD.trans w316566)
  intro P
  simp only [Finset.mem_filter]
  refine fun ⟨w572634, w773064⟩ => ⟨w572634, fun hP => w773064 ?_⟩
  by_cases h7 : 7 ≤ (P : ℕ)
  · refine w119806 r m k sc.n g i₀ _ _ P h7 hmn ?_
    intro E E' hE
    have := hP E E' hE
    simp only [dif_pos h7] at this
    exact this.trans hε2
  · intro E E' hE
    simp only [w967363, w221593, dif_neg h7, dist_self]
    exact w921895.le

end w920300.v359527.w664613
