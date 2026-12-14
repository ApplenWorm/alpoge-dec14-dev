module

public import P.M85243
public import P.M38826
public import P.M52190
public import P.M48366
public import P.M30836
public import P.M89592
public import P.M35045
public import P.M69272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w883580 w357961 w357961.w080701 w903466

theorem w087887 (hS : w416668) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → w849085 m a → (∀ j μ, a j μ ≤ 1) → g.w616240 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : w920300.w551197 w sc q a, ∀ X : w131897 → ZMod q, w369767 X →
        |w225675 (ζ.Y X) ^ 2 - w081091 sc.n a a| ≤ 1 / sc.T ∧
          |w530770 (ζ.Y X) (w851296 w.A.tow058570 X) - w604244 sc.n a| ≤ 1 / sc.T ∧
          w.v090508 (ζ.Y X) sc.G sc.G (1 / sc.T) := by
  obtain ⟨cS, hSt⟩ := w614766.w623048 hS
  obtain ⟨w010438, w434634⟩ := w614766.w866976 hS
  obtain ⟨cN, w194011⟩ := w614766.w958357 hS
  obtain ⟨w151872, hIn⟩ := w614766.w635191 hS (w010438 + cN)
  refine ⟨cS + w010438 + w151872, ?_⟩
  intro w sc g hR hG q₀ hq₀ w474728 l L w717807 hL a m hm hst hle hon w054873 q _ hq w142431
  have w181343 : w614766.w192698 (cS + w010438 + w151872) sc g q₀ l L m a q :=
    ⟨hR, hG, hq₀, w474728, w717807, hL, hm, hst, hle, hon, w054873, hq, w142431⟩
  obtain ⟨w093538, w908112, w224738, w833019, Q₀, _, w686030, w595275, w938919, ⟨J₀⟩⟩ := hIn w sc g q₀ l L m a q (w181343.mono (by omega))
  have hT : 100 ≤ sc.T := sc.w487912
  have w215328 : ∀ X : w131897 → ZMod q, w369767 X → ∃ B₀ : w131897 → ZMod Q₀, w369767 (v908891 B₀ X) := by
    intro X hX
    obtain ⟨E, hE, hi⟩ := w264918 (ZMod Q₀) hX.1
    exact ⟨E, w250976.2 ⟨hE, hX, hi⟩⟩
  refine ⟨{ tow889322 := w889322.proj (w614766.w474631 J₀ q), cell := ?_ }, ?_⟩
  · intro Q _ hQ w119461 J B X hBX
    have w707912 : w369767 (v908891 B X) := hBX
    obtain ⟨B₀, hB₀⟩ := w215328 X (w250976.1 w707912).2.1
    show dist _ ((w889322.proj (w614766.w474631 J₀ q)).Y X ⊞₂ _) ≤ _
    rw [w889322.w636330 _ B₀ X hB₀, w614766.w144021]
    have h1 := hSt w sc g q₀ l L m a q (w181343.mono (by omega)) Q hQ w119461 J B X w707912
    have h2 := w434634 (w010438 + cN) (by omega) w sc g q₀ l L m a q (w181343.mono (by omega)) w093538 w908112 w224738 Q hQ w119461
      Q₀ w686030 w938919 J J₀ B B₀ X w707912 hB₀
    have h3 : dist (w831599 X (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) ⊞₂ w851296 w.A.tow058570 B)
        (w831599 X (J₀.Y (v156606 B₀ (w136914 X)) ⊞₂ w851296 w.A.tow058570 B₀) ⊞₂ w851296 w.A.tow058570 B) ≤ 3 / (4 * sc.T) := by
      refine (w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2
    have h4 : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) ≤ 1 / sc.T := by
      have w404670 : 0 < sc.T := by linarith
      have : (4 * sc.T)⁻¹ + 3 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
      exact this.le
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h3).trans h4)
  · intro X hX
    obtain ⟨B₀, hB₀⟩ := w215328 X hX
    show |w225675 ((w889322.proj (w614766.w474631 J₀ q)).Y X) ^ 2 - _| ≤ _ ∧
      |w530770 ((w889322.proj (w614766.w474631 J₀ q)).Y X) _ - _| ≤ _ ∧
      w.v090508 ((w889322.proj (w614766.w474631 J₀ q)).Y X) _ _ _
    rw [w889322.w636330 _ B₀ X hB₀, w614766.w144021]
    have hA1 : 1 ≤ (w614766.w197611 sc (w010438 + cN) w093538 w908112).T := by show (1 : ℝ) ≤ 4 * sc.T; linarith
    have w314142 : (q : ℝ) * (w614766.w197611 sc (w010438 + cN) w093538 w908112).T ^ cN ≤ Q₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans w595275
    obtain ⟨hn, hip, y, hy, hd⟩ := w194011 w _ g q₀ l L m a q (w224738.mono (by omega)) Q₀ w314142 w938919 J₀ B₀ X hB₀
    have w414016 : 1 / (w614766.w197611 sc (w010438 + cN) w093538 w908112).T ≤ 1 / sc.T := by
      show 1 / (4 * sc.T) ≤ 1 / sc.T
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have w633919 : (w614766.w197611 sc (w010438 + cN) w093538 w908112).G ^ 10 ≤ sc.G := by
      show (max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))) ^ 10 ≤ sc.G
      rcases le_total (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) with h | h
      · rw [max_eq_right h, w614766.w570484 (by linarith [sc.w935568])]
      · rw [max_eq_left h]; exact w833019
    replace hy := hy.mono w633919 w633919
    exact ⟨hn.trans w414016, hip.trans w414016, y, hy, hd.trans w414016⟩

theorem w991620 (hS : w416668) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → w849085 m a → (∀ j μ, a j μ ≤ 1) → g.w616240 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
      ∃ ζ : w920300.w551197 w sc q a, w920300.w648824.w464626 ζ := by
  obtain ⟨c, hc⟩ := w087887 hS
  refine ⟨c, ?_⟩
  intro w sc g hR hG q₀ hq₀ w474728 l L w717807 w354342 a m hm ha w350689 hon w054873 q _ hq hlq
  obtain ⟨ζ, hζ⟩ := hc w sc g hR hG q₀ hq₀ w474728 l L w717807 w354342 a m hm ha w350689 hon w054873 q hq hlq
  exact ⟨ζ, ⟨fun X hX => (hζ X hX).1, fun X hX => (hζ X hX).2.1, fun X hX => (hζ X hX).2.2⟩⟩

end w920300.v476208
