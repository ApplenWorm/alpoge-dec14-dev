module

public import P.M82504
public import P.M30793
public import P.M19704
public import P.M40472
public import P.M93934
public import P.M63204
public import P.M67785
public import P.M27969
public import P.M00916
public import P.M88786
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w876549 (hH : w416668) (hR : w327258) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : w816080) (g' : w566519), 4 * w223642 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n → w579524 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, w518834 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, w223642 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) →
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.w158275 j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) →
    ∀ J : ∀ i, w.w514595 sc' (2 ^ k i) (w883580.Cone.w398937 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
    ∀ δ₀ : ℝ, Le (w345773 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322))
        (w954675 (w := w) 𝓔 N ϖ R) δ₀ →
      Le (fun (A : w536022 κ m → ZMod (2 ^ sc'.n)) (x : w799124 𝓔 N) =>
          fun α => A α + ((w877402 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
        (w889322.w780036 (5 * m : ℝ≥0)) (w954675 (w := w) 𝓔 N ϖ R) (δ₀ + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) := by
  obtain ⟨w873598, w130284, hTop⟩ := w006428 hH hR
  refine ⟨w873598 + 10, w130284 + 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N w990699 ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 R hR1 w043364 sc' g' hn' w745764 hω hT' hG hβ
    he1 w441559 k w764736 w311565 w942730 w999132 w917051 w730263 J δ₀ hle
  obtain ⟨⟨-, -⟩, -, -, w874779, -⟩ := w745764.w654594
  obtain ⟨w017283, -, -⟩ := w745764.w350050
  have w879478 : (100 : ℝ) ≤ sc'.T := sc'.w487912
  have w857782 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) w879478
  have w195375 : 1 ≤ g'.β := le_trans (one_le_pow₀ w857782) w874779
  have w320978 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w080981 : w111917 w130284 sc' g' := w111917.mono (by omega) w745764.w654594
  have hrp : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have w404670 : (0 : ℝ) ≤ sc'.T := le_trans (by norm_num) w857782
  have w968923 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670 _
  have w890963 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by
    rw [hT']; exact w311565 i
  have htop : ∀ i, ∀ B : w131897 → ZMod (2 ^ k i), w369767 B →
      dist (w831599 (fun o => ((B o).val : ZMod (2 ^ sc'.n)))
          ((J i).Y B ⊞₂ (sc'.T ^ 2).toNNReal • w851296 w.A.tow058570 fun o => (B o).val / 2 ^ sc'.n))
        (w851296 w.A.tow058570 fun o => ((B o).val : ZMod (2 ^ sc'.n))) ^ 2 ≤ w873598 * sc'.n / sc'.T := by
    intro i B hB
    have hY : sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (w130284 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := by
      have hmono : (g'.β * sc'.T) ^ (w130284 * (sc'.n + 1)) ≤ (g'.β * sc'.T) ^ ((w130284 + 3000) * (sc'.n + 1)) :=
        pow_le_pow_right₀ w320978 (Nat.mul_le_mul_right (sc'.n + 1) (by omega : w130284 ≤ w130284 + 3000))
      rcases le_total (sc'.Y ^ sc'.n) 0 with hy | hy
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)) (by positivity)
      · exact le_trans (mul_le_mul_of_nonneg_left hmono hy) (w917051 i)
    have w354342 : (2 : ℝ) ^ k i ≤ Real.exp sc'.T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k i)]
      exact Real.exp_le_exp.2 (by linarith only [w890963 i, hrp, w968923])
    have h1 := hTop w sc' g' w080981 (by rw [hT']; exact he1) (by rw [hT']; exact w441559) (k i) (w999132 i) hY w354342
    rw [w730263] at h1
    exact h1 (J i) B hB
  clear hTop
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w394628 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have hν : (sc'.n : ℝ) * Real.log 2 ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    have h0 : (sc'.n : ℝ) ≤ k 0 := by exact_mod_cast w999132 0
    calc (sc'.n : ℝ) * Real.log 2 ≤ k 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ k 0) := (Real.log_pow _ _).symm
      _ ≤ _ := w890963 0
  have w119461 : ∀ α : w536022 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    push_cast; exact w890963 α.2
  have w071735 : ∀ α : w536022 κ m, 0 ≤ Real.log ((2 ^ k α.2 : ℕ) : ℝ) := fun α =>
    Real.log_nonneg (by push_cast; exact one_le_pow₀ (by norm_num))
  obtain ⟨hσ, w551961, hτ1, hnum⟩ := w578975.w326817 (T := sc'.T) (Θ := Θ) (θ := ((5 * m : ℝ≥0) : ℝ))
    (I := (Fintype.card (w536022 κ m) : ℝ)) (R := max w223642 0) (P := (2 : ℝ) ^ sc'.n)
    (S := ∑ α : w536022 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ)) (ν := (sc'.n : ℝ)) (C := (w873598 : ℝ))
    w017283 hS.w076532
    (by rw [hT']; exact le_trans (pow_le_pow_right₀ w650868 (by omega)) hS.w241964)
    (by positivity) (by push_cast; linarith only [w394628])
    (by positivity)
    (by
      rw [hcard]
      have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hS.w823281 (by linarith only [w394628]) (by positivity) (by linarith only [w650868])
      nlinarith only [h1, w650868])
    (le_max_right _ _)
    (by rcases le_total w223642 0 with h | h
        · rw [max_eq_right h]; simp
        · rw [max_eq_left h, hT']; exact hn')
    (by positivity)
    (Finset.sum_nonneg fun α _ => w071735 α)
    (by
      calc ∑ α : w536022 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ ∑ _α : w536022 κ m, sc'.T ^ (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun α _ => by linarith only [w119461 α, w968923]
        _ = _ := by simp)
    (by positivity) hν (by positivity)
    (by have := hS.w655083; push_cast at this; linarith only [this])
  have h1 := v477383.w522502 hle (w578975.w771594 (κ := κ) w999132)
  have hM := v477383.w892367 (v477383.w546029 (w578975.w771594 (κ := κ) w999132))
    (v477383.w171939 (5 * m : ℝ≥0) (w648824.w992261 (sc := sc') w745764.w350050 (by rwa [hT'] at hσ ⊢)
      (Q := fun α : w536022 κ m => 2 ^ k α.2) (fun α => by linarith only [w119461 α, w968923]) (fun α => J α.2) le_rfl))
  have h2 := v477383.w629013 h1 (w578975.w888814 𝓔 N) w551961 hτ1
    (by
      first
      | exact w578975.w372724 (κ := κ) (N := N) w999132 (𝓔 := 𝓔) w279686
      | (convert w578975.w372724 (κ := κ) (N := N) w999132 (𝓔 := 𝓔) w279686 using 4 <;> rfl)
      | (convert w578975.w372724 (κ := κ) (N := N) w999132 (𝓔 := 𝓔) w279686 using 2 <;> simp)) hM
  have h3 := v477383.v637389 h2 (v477383.w051597.w076592 (w := w) (w578975.w888814 𝓔 N)
    ((5 * m : ℝ≥0) * (sc'.T ^ 2).toNNReal) Prod.snd (fun _ _ => rfl))
  have h4 := v477383.w432844 (w643525 := fun (A : w536022 κ m → ZMod (2 ^ sc'.n)) (x : w799124 𝓔 N) =>
      fun α => A α + ((w877402 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
    (fun x => (Equiv.addRight fun α => ((w877402 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n))).bijective)
    (fun _ _ => rfl) h3
  have h5 := v477383.w257263 h4 (w578975.w018503 w999132 J (5 * m : ℝ≥0) htop)
  have hz : v477383.w623087 (v477383.add (w954675 (w := w) 𝓔 N ϖ R) v477383.v665726) (w954675 (w := w) 𝓔 N ϖ R) 0 := by
    intro X hX
    simp [v477383.add, w889322.w883630, v477383.v665726]
  have w911673 := v477383.w958393 h5 hz
  refine v477383.w879698 w911673 ?_
  have w462571 : Θ ^ 10 ≤ Θ ^ (w873598 + 10) := pow_le_pow_right₀ w650868 (by omega)
  have w414016 : 0 ≤ sc.T ^ (-(1 / 81 : ℝ)) := Real.rpow_nonneg (by rw [← hT']; exact w404670) _
  rw [hT'] at hnum
  simp only [w648824.v670591]
  rw [hT']
  linarith only [hnum, mul_le_mul_of_nonneg_right w462571 w414016]

end w920300.Filter
