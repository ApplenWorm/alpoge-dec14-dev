module

public import P.M93831
public import P.M91936
public import P.M16394
public import P.M01095
public import P.M48199
public import P.M42909

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w513466

open w883580 w357961 w357961.w080701 w903466

variable (w : w178017) {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem w680418 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (hX : w369767 (fun ω k => X k ω)) : (w.w300709 N J X).v463997 = 0 := by
  unfold w883580.w178017.w300709 w883580.w178017.v377735
  exact w.w648343 _ _ fun k _ => (J k.1).mean _ ((w834876.mp hX).1 k)

theorem w073469 (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (hX : w369767 (fun ω k => X k ω)) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) :
    (w.v017853 N t Ω P A X).v463997 = 0 ∧ w225675 (w.v017853 N t Ω P A X) ≤ t * Real.sqrt (N * A.card * (Real.log P + z)) := by
  classical
  rw [w920300.w593375.w356763.w374627 w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (w834876 (E := fun k ω => X k ω)).mp hX
  have hc := fun k => w920300.w593375.w356763.w512233 w Ω P X hX
    (fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal) k
  refine ⟨w.w648343 _ _ fun k _ => (hc k).1, ?_⟩
  obtain ⟨-, hn, -⟩ := w154686 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have w011886 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hper : ∀ k : σ × Fin N, w225675 ((if k.1 ∈ A then t else 0).toNNReal • w851296 w.A.tow058570
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0 := by
    intro k
    obtain ⟨-, -, hL, w990265⟩ := hc k
    have w119855 := w899499 (hU k).1 w990265
    have w775326 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := w883580.w340130 (hU k).1
    rw [ZMod.card] at w775326
    have w392273 : w225675 (w851296 w.A.tow058570 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        Real.log (P : ℕ) + z := by
      rw [w761826 hL]; linarith [hq k.1]
    rw [w889675, mul_pow]
    split_ifs with hk
    · rw [Real.coe_toNNReal t ht]
      exact mul_le_mul_of_nonneg_left w392273 (sq_nonneg _)
    · simp
  have w725415 : (0 : ℝ) ≤ N * A.card * (Real.log (P : ℕ) + z) := by
    rcases A.eq_empty_or_nonempty with hA | ⟨α, -⟩
    · simp [hA]
    · have h0 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have hz : 0 ≤ Real.log (P : ℕ) + z := by linarith [hq α]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz
  have hsum : ∑ k : σ × Fin N, (if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0) =
      t ^ 2 * (N * A.card * (Real.log (P : ℕ) + z)) := by
    have key : ∀ c : ℝ, ∑ k : σ × Fin N, (if k.1 ∈ A then c else 0) = N * A.card * c := by
      intro c
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : σ, ∑ _y : Fin N, (if x ∈ A then c else 0) = N * (if x ∈ A then c else 0) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [key]
    ring
  have h2 : w225675 (w381257 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • w851296 w.A.tow058570
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2 := by
    rw [hn, mul_pow, Real.sq_sqrt w725415, ← hsum]
    exact Finset.sum_le_sum fun k _ => hper k
  calc _ = Real.sqrt (w225675 (w381257 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        w851296 w.A.tow058570 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (w603083 _)).symm
    _ ≤ Real.sqrt ((t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * Real.sqrt (N * A.card * (Real.log P + z)) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

theorem w807882 {g : w566519} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : w849085 n b) (ht : g.w616240 b)
    (h1 : ∀ m μ, b m μ ≤ 1) : w942090 n b ≤ n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
  have hβ := g.w751549
  have w400209 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have hsub : ∀ i < g.K, g.w158275 i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
    intro i hi μ hμ
    obtain ⟨h1, h2⟩ := hμ
    constructor
    · calc g.β ≤ g.β * Real.exp (i * g.η) :=
            le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le))
        _ < μ := h1
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le)
      have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this g.w890138.le
  have w167635 : ∀ m μ, (b m μ : ℝ) ≤ (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]; exact_mod_cast h1 m μ
    · rw [Set.indicator_of_notMem hμ, ht.2 m μ (fun i hi w494011 => hμ (hsub i hi w494011))]; simp
  have hint : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤ g.β * (Real.exp (g.K * g.η) - 1) := by
    intro m
    have w743437 : Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) ∩ Set.Ioi 0 = Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) :=
      Set.inter_eq_left.2 fun μ h => lt_trans hβ h.1
    calc ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _) ?_
            (Filter.Eventually.of_forall fun μ => w167635 m μ)
          refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
          refine integrableOn_const ?_
          rw [Measure.restrict_apply measurableSet_Ioc, w743437, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
      _ = g.β * (Real.exp (g.K * g.η) - 1) := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, w743437,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le
              (le_mul_of_one_le_right hβ.le w400209)]
          ring
  unfold w942090
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ _m ∈ Finset.range n, g.β * (Real.exp (g.K * g.η) - 1) := Finset.sum_le_sum fun m _ => hint m
    _ = n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem w368507 {ι : Type} (s : Finset ι) (c : ℝ≥0) (p : ι → w.A.M.F) (hp : ∀ i ∈ s, (p i).v463997 = 0) :
    (w381257 s fun i => c • p i).v463997 = 0 := by
  exact w.w586851 s (fun _ => c) p hp

theorem w384365 (P : Nat.Primes) (n : w.A.X P) : (w.A.pl P).b 0 n = 0 := by
  exact w883580.w384365 P n

theorem w063723 [IsEmpty σ] (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) : w.w300709 N J X = 0 := by
  unfold w883580.w178017.w300709 w883580.w178017.v377735
  rw [Finset.univ_eq_empty]
  simp only [w381257, Finset.toList_empty, List.map_nil, List.foldr_nil]

end w920300.w513466

end
