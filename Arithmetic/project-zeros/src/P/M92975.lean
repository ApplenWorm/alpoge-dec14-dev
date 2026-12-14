module

public import P.M24752
public import P.M52190
public import P.M12812
public import P.M10489
public import P.M87281
public import P.M74540

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w991225

open w883580 w357961 w357961.w080701 w903466

theorem w645484 {g : w566519} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) : i = j := by
  by_contra w713276
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.w158275 a → μ ∈ g.w158275 b → False := by
    intro a b hab ha hb
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.w890138.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.w751549.le
    simp only [w566519.w158275, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases Nat.lt_or_gt_of_ne w713276 with h | h
  · exact key h hi hj
  · exact key h hj hi

def w711884 (g : w566519) (l L m : ℕ) (hK : l + L ≤ g.K) : v298554 g L where
  w785716 := fun i => if i < l + L then m else 0
  anti := by
    intro i j hij
    show (if j < l + L then m else 0) ≤ (if i < l + L then m else 0)
    by_cases h1 : i < l + L
    · rw [if_pos h1]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (by omega)]
  flat := by
    intro i hi
    show (if i < l + L then m else 0) = (if 0 < l + L then m else 0)
    rw [if_pos (by omega), if_pos (by omega)]
  zero := by
    intro i hi
    show (if i < l + L then m else 0) = 0
    rw [if_neg (by omega)]

theorem w132508 (g : w566519) (l L m : ℕ) (hK : l + L ≤ g.K) : (w711884 g l L m hK).n ≤ m := by
  show (if 0 < l + L then m else 0) ≤ m
  split_ifs <;> omega

theorem w656035 (g : w566519) (l L m : ℕ) (hK : l + L ≤ g.K) (i : ℕ) :
    (w711884 g l L m hK).w721853 i = if i ∈ Finset.Ico l (l + L) then m else 0 := by
  show (if i < l + L then m else 0) - (if i + L < l + L then m else 0) = _
  by_cases h1 : i < l + L
  · by_cases h2 : l ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩), Nat.sub_zero]
    · rw [if_pos h1, if_pos (by omega), Nat.sub_self,
        if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]

theorem w759706 {g : w566519} {L : ℕ} (t : v298554 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.w158275 i₀)
    (hi : i₀ < n) : t.w114037 n d μ = if d < t.w721853 i₀ then 1 else 0 := by
  unfold v298554.w114037
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (w645484 h' hmem)) _
    · rfl

theorem w769007 {g : w566519} {L : ℕ} (t : v298554 g L) {n d : ℕ} {μ : ℝ}
    (h' : ∀ i < n, μ ∉ g.w158275 i) : t.w114037 n d μ = 0 := by
  unfold v298554.w114037
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem w581113 (hS : w416668) : ∃ cF : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 cF sc g →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → w849085 m a → (∀ j μ, a j μ ≤ 1) → g.w616240 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
    ∀ k : ℕ, m ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ (q₀ : ℝ) ^ k →
      (q₀ : ℝ) ^ k ≤ Real.exp sc.T →
    (∀ η : ℕ → ℝ → ℝ≥0, w849085 sc.n η → g.w616240 η → (∀ j μ, η j μ ≤ 1) →
      Nonempty (w.w514595 sc (q₀ ^ k) η)) →
    ∃ (η : ℕ → ℝ → ℝ≥0) (J' : w.w514595 sc (q₀ ^ k) η), (∀ j μ, a j μ ≤ η j μ) ∧
      ∀ X : w131897 → ZMod (q₀ ^ k), w369767 X →
        w530770 (J'.Y X) (w851296 w.A.tow058570 fun o => (X o).val / q₀ ^ m) ≤ 1 / sc.T := by
  obtain ⟨c, hc⟩ := w883580.v169393 hS (w147195 hS)
  refine ⟨c, ?_⟩
  intro w sc g w080981 q₀ _ hq w679150 l L w717807 w054873 a m hm ha w350689 _ haw k w062960 w800715 w974735 w365556
  have w147913 : (w711884 g l L m w717807).n ≤ m := w132508 g l L m w717807
  have w239573 : ((w711884 g l L m w717807).trunc (w711884 g l L m w717807).n).w321324 =
      (w711884 g l L m w717807).w114037 g.K := v298554.w242036 _
  have hIs : w849085 sc.n ((w711884 g l L m w717807).trunc (w711884 g l L m w717807).n).w321324 :=
    v298554.w303357 _ (w147913.trans hm)
  have w408410 : g.w616240 ((w711884 g l L m w717807).trunc (w711884 g l L m w717807).n).w321324 := by
    rw [w239573]
    refine ⟨fun d i hi μ hμ μ' hμ' => ?_, fun d μ hμ => w769007 _ hμ⟩
    rw [w759706 _ hμ hi, w759706 _ hμ' hi]
  have hle : ∀ j μ, ((w711884 g l L m w717807).trunc (w711884 g l L m w717807).n).w321324 j μ ≤ 1 := by
    intro j μ
    rw [w239573]
    by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      rw [w759706 _ w494011 hi]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    · push_neg at hμ
      rw [w769007 _ hμ]
      exact zero_le_one
  have w112245 : ∀ j μ, a j μ ≤ ((w711884 g l L m w717807).trunc (w711884 g l L m w717807).n).w321324 j μ := by
    intro j μ
    by_cases h0 : a j μ = 0
    · rw [h0]; exact zero_le
    · obtain ⟨i, w626046, w494011⟩ := haw j μ h0
      have hjm : j < m := by
        by_contra hj
        exact h0 (by rw [ha.2.2.2 j (not_lt.mp hj)]; rfl)
      have w838541 : i < g.K := by
        have := (Finset.mem_Ico.mp w626046).2
        omega
      rw [w239573, w759706 _ w494011 w838541, w656035, if_pos w626046, if_pos hjm]
      exact w350689 j μ
  obtain ⟨J⟩ := w365556 _ hIs w408410 hle
  refine ⟨_, J, w112245, fun X hX => ?_⟩
  exact hc w sc g w080981 ⟨q₀, hq⟩ w679150 L (w711884 g l L m w717807) (w147913.trans hm) w054873 k m w147913 w062960 w800715 w974735 J X hX

end w920300.v476208.w991225
