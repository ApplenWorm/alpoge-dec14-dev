module

public import P.M91130
public import P.M69944
public import P.M48164
public import P.M82399
public import P.M07945
public import P.M14048
public import P.M60266
public import P.M98130
public import P.M86573
public import P.M08609
public import P.M58936

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216 w920300.v599355

theorem w981261 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, w883580.w081091 sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.w514595 sc q (a φ),
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ 4 ≤ 2 ^ e →
      Le (w870006 𝓔 N (2 ^ e)) (w966174 (w964453 h) (κ * ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          v173046.v493246 (fun _ : w536022 κ m => 2 ^ e) v 0 (v173046.w782227 (Q := fun _ : w536022 κ m => q) 0 fun α => J₀ α.1))
        (w954675 (w := w) 𝓔 N (w964453 h) R) (w648824.v670591 sc 6) := by
  obtain ⟨w123429, hA⟩ := w187325.w996897 hH
  obtain ⟨w725714, hB⟩ := w187325.w402183 hH
  obtain ⟨w308147, hF⟩ := w187325.w325311 hH
  refine ⟨max w123429 (max w725714 w308147), fun ce hce w779472 => ?_⟩
  obtain ⟨CA, hA⟩ := hA ce (le_trans (le_max_left _ _) hce) w779472
  obtain ⟨w450218, hB⟩ := hB ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce) w779472
  obtain ⟨w929030, hF⟩ := hF ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce) w779472
  refine ⟨max CA (max w450218 w929030), fun C hC => ?_⟩
  obtain ⟨w929975, hA⟩ := hA C (le_trans (le_max_left _ _) hC)
  obtain ⟨w010438, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨cF, hF⟩ := hF C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max 2 (max w929975 (max w010438 cF)), ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS e q _ he w681963 hq hq' a ha J₀ 𝓔 hE hN
  have w970366 : w929975 ≤ max 2 (max w929975 (max w010438 cF)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have w536415 : w010438 ≤ max 2 (max w929975 (max w010438 cF)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcF : cF ≤ max 2 (max w929975 (max w010438 cF)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have w009678 : 2 ≤ max 2 (max w929975 (max w010438 cF)) := le_max_left _ _
  have w925635 := fun v w573381 => hA _ w970366 B x w sc h η ε Θ m κ kl w202795 N R hS e q he w681963 hq hq' a ha J₀ 𝓔 hE hN v w573381
  have w023342 := fun v w573381 => hB _ w536415 B x w sc h η ε Θ m κ kl w202795 N R hS e q he w681963 hq hq' a ha J₀ 𝓔 hE hN v w573381
  have w312363 := fun v w573381 => hF _ hcF B x w sc h η ε Θ m κ kl w202795 N R hS e q he w681963 hq hq' a ha J₀ 𝓔 hE hN v w573381
  have w605118 : ∀ i : Fin 3, w071925 i = some (-1) ∨ w071925 i = some (-2) ∨ w071925 i = none := by
    intro i
    fin_cases i <;> simp [w071925]
  have w767044 : 0 < h := hS.hh
  have hϖ : 0 < w964453 h := Real.toNNReal_pos.mpr (by positivity)
  have w167635 : w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have w879478 : (100 : ℝ) ≤ sc.T :=
    le_trans (by calc (100 : ℝ) = 10 ^ 2 := by norm_num
                    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hS.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w879478
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one w857782
  have w112154 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ w857782 w009678) hS.w370779.w712866
  have hbase : ((w964453 h : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have w428888 : sc.T ≤ ((w964453 h : ℝ≥0) : ℝ) := by
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left w879478 w404670]
  have hnum := w187325.w288203 sc hS.w350050 _ w428888
  unfold w954675 w966174
  refine w920300.v477383.w879698 (w920300.v477383.w196144 (w920300.v477383.w322387 w999859 w167635 (by norm_num) hϖ
    (fun i => w925635 (w071925 i) (w605118 i)) (fun i => w023342 (w071925 i) (w605118 i))
    (fun i => w312363 (w071925 i) (w605118 i))) 3) ?_
  push_cast
  linarith

end w920300.Base.w153456
