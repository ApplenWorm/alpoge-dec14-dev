module
public import P.M93831
public import P.M99911
public import P.M61396
public import P.M71620
public import P.M42909
public import P.M27767
public import P.M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

theorem v088177.w284568 {g : w566519} (s : v088177 g) (n : ℕ) :
    (1 - g.η) * w942090 n s.w321324 ≤ s.w067508 := by
  classical
  have hβ := g.w751549
  have hη := g.w890138
  have w387727 := g.w551512
  have hm : ∀ i : ℕ, MeasurableSet (g.w158275 i) := fun i => measurableSet_Ioc
  have hle : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := by
    intro i
    have : (i : ℝ) * g.η ≤ (i + 1) * g.η := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hβ.le
  have hsub : ∀ i : ℕ, g.w158275 i ⊆ Set.Ioi 0 := by
    intro i μ hμ
    exact lt_trans (by positivity) hμ.1
  have hI : ∀ i : ℕ, Integrable ((g.w158275 i).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i
    have h : IntegrableOn (fun _ => (1 : ℝ)) (g.w158275 i) volume := by
      unfold w566519.w158275
      exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (h.integrable_indicator (hm i)).integrableOn
  have w313712 : ∀ i : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (g.w158275 i).indicator (fun _ => (1 : ℝ)) μ =
      g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η) := by
    intro i
    rw [integral_indicator (hm i), Measure.restrict_restrict (hm i), Set.inter_eq_left.mpr (hsub i),
      setIntegral_const]
    simp only [Measure.real, w566519.w158275, Real.volume_Ioc, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle i))]
  have w167635 : ∀ (m : ℕ) (μ : ℝ), (s.w321324 m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) * (g.w158275 i).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    simp only [v088177.w321324, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hμ : μ ∈ g.w158275 i <;> split_ifs <;> simp [hμ, Set.indicator_apply]
  have hm1 : ∀ m : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (s.w321324 m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    intro m
    simp_rw [w167635 m]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, w313712 i]
  have hD : w942090 n s.w321324 = ∑ i ∈ Finset.range g.K,
      (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    unfold w942090
    simp_rw [hm1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hD, Finset.mul_sum]
  unfold v088177.w067508
  refine Finset.sum_le_sum fun i _ => ?_
  have w810971 : (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) ≤ (s.f i : ℝ) * s.φ i := by
    have hc : ((Finset.range n).filter (fun m => m < s.f i)).card ≤ s.f i := by
      calc _ ≤ (Finset.range (s.f i)).card := Finset.card_le_card (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
        _ = s.f i := Finset.card_range _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (NNReal.coe_nonneg _)
  have he := Real.exp_pos ((i : ℝ) * g.η)
  have h1 : Real.exp ((i + 1) * g.η) = Real.exp (i * g.η) * Real.exp g.η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - g.η) * Real.exp g.η ≤ 1 := by
    have h3 := Real.add_one_le_exp (-g.η)
    have h4 : Real.exp (-g.η) * Real.exp g.η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos g.η]
  have w036682 : (1 - g.η) * (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) ≤
      g.η * (g.β * Real.exp (i * g.η)) := by
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hβ he))
    nlinarith [h5]
  have w087017 : 0 ≤ 1 - g.η := by linarith
  have hlen0 := sub_nonneg.2 (hle i)
  have hfφ : 0 ≤ (s.f i : ℝ) * s.φ i := by positivity
  calc (1 - g.η) * ((∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)))
      ≤ (1 - g.η) * (((s.f i : ℝ) * s.φ i) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by gcongr
    _ = ((s.f i : ℝ) * s.φ i) * ((1 - g.η) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by ring
    _ ≤ ((s.f i : ℝ) * s.φ i) * (g.η * (g.β * Real.exp (i * g.η))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem w653444 (hH : w416668) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (w681938 : σ → v088177 g) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N (fun α => (w681938 α).w321324) q Ω → (∀ α i, (w681938 α).φ i = 1) →
      (∀ α i, (w681938 α).f i ≤ sc.n) →
    ∀ (J : ∀ α, w.w514595 sc (q α) (w681938 α).w321324) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 4 ≤
        ∑ P ∈ Ps, Real.log P * (w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) -
          N * ∑ α ∈ A, (w681938 α).w067508) := by
  classical
  obtain ⟨c₂', w591178, hC⟩ := w006634 hH 7
  obtain ⟨cS, w965514⟩ := w593375.w276183.w750984 hH
  refine ⟨2 * c₂' + 13, w591178 + cS + 30, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N w681938 q Ω _ hF hφ hf J A Ps hPs X hX
  have w088852 : (100 : ℝ) ≤ S := le_trans hM.w297860 hM.w687568
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w814361 : 0 < g.β := g.w751549
  have hST : S ^ 30 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.w247389
  have w874779 : sc.T ^ (w591178 + cS + 30) ≤ g.β := hM.w654594.2.2.2.1
  have w174462 : sc.T ^ 30 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by omega)) w874779
  have w441020 : sc.T ≤ g.β := le_trans (le_self_pow₀ w857782 (by norm_num)) w174462
  have w195375 : (1 : ℝ) ≤ g.β := le_trans w857782 w441020
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w072368 : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by norm_num)) hST
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
  have w190075 : S ^ 20 ≤ (N : ℝ) := hF.w265841
  have w624816 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) w190075
  have hN1 : 1 ≤ N := by exact_mod_cast w624816
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have w532320 : Fintype.card σ = 0 := Fintype.card_eq_zero
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have w363308 : w.w300709 N J X = 0 := by
      unfold w178017.w300709 w178017.v377735
      rw [Finset.univ_eq_empty, w199003]
    rw [w532320, hA, w363308]
    simp [w178017.w726261, w883580.w384365]
  have w578897 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  have w302204 : (Fintype.card σ : ℝ) ≤ S := hF.card_le
  have w333658 : (0 : ℝ) ≤ z := by linarith [hM.w297860]
  have w055033 : z ≤ S := hM.w687568
  have w650175 : z ≤ sc.T := le_trans w055033 w072368
  have w602379 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans w302204 w072368
  have w400209 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w238992 : Real.exp (g.K * g.η) ≤ 2 := hM.w419725
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have hnz : (sc.n : ℝ) ≤ z := hM.w804391
  have w846707 : 0 ≤ w887499 sc g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w814361.le) (Real.exp_pos _).le
  have w959106 : g.β ≤ w887499 sc g := by
    unfold w887499
    have : 1 ≤ (sc.n : ℝ) * Real.exp (g.K * g.η) := one_le_mul_of_one_le_of_one_le hn1 w400209
    nlinarith
  have w342257 : w887499 sc g ≤ 2 * z * g.β := by
    unfold w887499
    have h1 : (sc.n : ℝ) * Real.exp (g.K * g.η) ≤ z * 2 := mul_le_mul hnz w238992 (Real.exp_pos _).le w333658
    nlinarith
  have w241634 : w887499 sc g ≤ g.β * sc.T := by
    have w109726 : 2 * z ≤ sc.T := by nlinarith
    nlinarith
  have w720758 : g.β / sc.T ≤ w887499 sc g := le_trans (div_le_self w814361.le w857782) w959106
  have hRS : w111917 cS sc g := w111917.mono (by omega) hM.w654594
  have w006444 : w698470 w591178 sc g S z := ⟨w111917.mono (by omega) hM.w654594, hM.w297860, hM.w687568,
      le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.w247389, hM.w804391, hM.w746105, hM.w755441, hM.w419725, hM.w551512,
      le_trans (pow_le_pow_right₀ w320978 (by omega)) hM.w919198⟩
  obtain ⟨hU, -⟩ := (w834876 (E := fun k ω => X k ω)).mp hX
  have w722820 : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, w724075, -⟩ := v052466.w953472.exists sc.ω ((J α₀).names (X (α₀, ⟨0, hN1⟩)) (hU _)) sc.w061857
    have h7 : (7 : ℝ) ≤ P₀ := by exact_mod_cast sc.ω.w899016 P₀ w724075
    linarith [(sc.w694196 P₀ w724075).2]
  have w515559 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ w722820
  have hqm : ∀ c₀ : ℕ, c₀ ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := fun c₀ hc α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w320978 hc) (by linarith)) (hF.w131027 α)
  have w225238 : ∀ α, 1 ≤ Ω α := fun α =>
    Nat.pos_of_dvd_of_pos (hF.w594112 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  have w903043 : ∀ α, sc.T ^ cS ≤ Ω α := by
    intro α
    have h1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ 2 * sc.T ^ c' * Ω α := le_trans (hF.w131027 α) (hF.w535265 α)
    have w461882 : 0 < sc.T ^ c' := pow_pos (by linarith) _
    have w499475 : 0 ≤ g.β ^ c' * sc.T ^ c' := mul_nonneg (pow_nonneg w814361.le _) w461882.le
    rw [mul_pow] at h1
    have h2 : g.β ^ c' * sc.T ^ c' ≤ (2 * Ω α) * sc.T ^ c' := by nlinarith
    have h3 : g.β ^ c' ≤ 2 * Ω α := le_of_mul_le_mul_right h2 w461882
    have h4 : g.β ≤ g.β ^ c' := le_self_pow₀ w195375 (by omega)
    have e1 : sc.T ^ (cS + 1) ≤ sc.T ^ (w591178 + cS + 30) := pow_le_pow_right₀ w857782 (by omega)
    have e2 : 2 * sc.T ^ cS ≤ sc.T ^ (cS + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) cS]
    linarith
  have w490497 : ∀ α, (Ω α : ℝ) * sc.T ^ cS ≤ q α := fun α => le_trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w857782 (by omega)) (Nat.cast_nonneg _)) (hF.w394479 α)
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ (w591178 + cS + 30))⁻¹ := hM.w654594.1.1
    have w236722 : 0 < sc.T ^ (w591178 + cS + 30) := pow_pos (by linarith) _
    have h2 : 100 * sc.T ≤ sc.T ^ (w591178 + cS + 30) := by
      have : sc.T ^ 2 ≤ sc.T ^ (w591178 + cS + 30) := pow_le_pow_right₀ w857782 (by omega)
      have w715732 : 100 * sc.T ≤ sc.T ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right w879478 (by linarith)
      linarith
    have h3 : sc.e * sc.T ^ (w591178 + cS + 30) ≤ 1 := by
      calc _ ≤ (sc.T ^ (w591178 + cS + 30))⁻¹ * sc.T ^ (w591178 + cS + 30) := mul_le_mul_of_nonneg_right h1 w236722.le
        _ = 1 := inv_mul_cancel₀ w236722.ne'
    calc 100 * sc.e * sc.T = sc.e * (100 * sc.T) := by ring
      _ ≤ sc.e * sc.T ^ (w591178 + cS + 30) := mul_le_mul_of_nonneg_left h2 sc.w126749.le
      _ ≤ 1 := h3
  have w491383 : (g.K : ℝ) * g.η ≤ 1 := by linarith [Real.add_one_le_exp ((g.K : ℝ) * g.η)]
  have w804651 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.w890138.le
  have w941284 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by nlinarith
  have w298972 : (N : ℝ) ^ 10 ≤ sc.T := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hF.w880545 10
    rwa [← Real.rpow_natCast (sc.T ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by linarith),
      show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hs : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then w887499 sc g else 0) = 0 ∨
      (g.β / sc.T ≤ (if α ∈ A then w887499 sc g else 0) ∧
        (if α ∈ A then w887499 sc g else 0) ≤ g.β * sc.T) := by
    intro α _
    by_cases h : α ∈ A
    · right; rw [if_pos h]; exact ⟨w720758, w241634⟩
    · left; rw [if_neg h]
  have w630804 : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then w887499 sc g else 0) ≤ w887499 sc g := by
    intro α _; split_ifs <;> linarith
  have w522544 : 0 < ((N : ℝ) ^ 2 * S ^ 10)⁻¹ := inv_pos.2 (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 10))
  have hδ1 : ((N : ℝ) ^ 2 * S ^ 10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ w624816) (one_le_pow₀ hS1))
  let ν : v746865.v001272 w.A :=
    { supp := Ps
      n := fun ℓ => (w.A.pl ℓ).v885041 (w.v017853 N (w887499 sc g) Ω ℓ A X)
      w907786 := fun ℓ => ((w.A.pl ℓ).w453492 (w.v017853 N (w887499 sc g) Ω ℓ A X) 0).2.1 }
  have w847432 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then w887499 sc g else 0).toNNReal • w851296 w.A.tow058570
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := fun P _ => by
    show (w.A.pl P).v885041 (w.v017853 N (w887499 sc g) Ω P A X) = _
    rw [w593375.w356763.w374627 w N (w887499 sc g) Ω P A X hX]
  obtain ⟨y, hyR, w590547, w492350⟩ := w965514 w hI sc g hRS σ w602379 w681938 hf (fun _ => g.β * Real.exp (g.K * g.η))
    (fun α => w593375.w356763.v746011 (w681938 α)) q z (hqm cS (by omega)) hF.w221366 w650175 J (S ^ c₂')
    (g.β * S ^ c₂') (S ^ 7)⁻¹ √((Fintype.card σ : ℝ) * (z + 1)) (one_le_pow₀ hS1)
    (fun X' hX' => hC w sc g S z w006444 σ w302204 (fun α => (w681938 α).w321324) hF.tiles q (hqm w591178 (by omega)) hF.w221366 J X' hX')
    (fun X' hX' => w593375.w356763.w066774 w J hF.tiles w941284 he X' hX')
    Ω w225238 w903043 w490497 Ps (fun P hP => (hPs P hP).2) (fun α _ => if α ∈ A then w887499 sc g else 0)
    (fun _ => w887499 sc g) hs w630804 (fun _ => w846707) (fun _ => w241634) N hN1 ((N : ℝ) ^ 2 * S ^ 10)⁻¹ w522544 hδ1 X hX ν rfl w847432
  have w719483 : (w.w300709 N J X).v463997 = 0 :=
    w.w648343 Finset.univ _ fun k _ => (J k.1).mean _ (hU k)
  have w885927 : ∀ P : Nat.Primes, (w.v017853 N (w887499 sc g) Ω P A X).v463997 = 0 := by
    intro P
    unfold w178017.v017853
    exact w.w648343 _ _ fun k _ =>
      (w593375.w356763.w512233 w Ω P X hX (fun _ => (w887499 sc g).toNNReal) k).1
  have hb : ∀ P ∈ Ps, (w.A.pl P).b y (ν.n P) - (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (w887499 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) ≤
      w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) := by
    intro P _
    have hl := w157526 (w.A.pl P) hyR.mean w719483 (ν.w907786 P)
    have hd : dist (ν.n P) v887503.o = w225675 (w.v017853 N (w887499 sc g) Ω P A X) := by
      show dist ((w.A.pl P).v885041 (w.v017853 N (w887499 sc g) Ω P A X)) v887503.o = _
      rw [(w.A.pl P).w128974, w738729 (w885927 P)]
    have hn := w593375.w356763.w073469 w N w846707 Ω P A X hX w333658 hF.w221366
    have w728137 : dist y (w.w300709 N J X) * dist (ν.n P) v887503.o ≤ (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (w887499 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) := by
      rw [hd]; exact mul_le_mul w590547 hn (w603083 _) (le_trans dist_nonneg w590547)
    have h2 := (abs_le.mp hl).2
    show _ ≤ (w.A.pl P).b (w.w300709 N J X) (ν.n P)
    linarith
  have w215061 : 0 ≤ w.d.D y := w.d.w285291 hyR.fin
  have w937869 : w.d.w664959 ν y = w.d.D y - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) := rfl
  have hγ : ∀ P ∈ Ps, ∑ α, ((w681938 α).w464261 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then w887499 sc g else 0) P -
      g.β / (2 * sc.T)) = (∑ α ∈ A, (w681938 α).w067508) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T)) := by
    intro P hP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have h1 : ∀ α, (w681938 α).w464261 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then w887499 sc g else 0) P =
        if α ∈ A then (w681938 α).w067508 else 0 := by
      intro α
      split_ifs
      · exact w593375.w356763.w533894 sc (w681938 α) (hf α) (hPs P hP).1
      · exact w593375.w356763.w340869 (w681938 α) _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_ite_mem, Finset.univ_inter]
  have w640087 : ∑ P ∈ Ps, Real.log P * ((N : ℝ) * (∑ α, ((w681938 α).w464261 (g.β * Real.exp (g.K * g.η))
        (if α ∈ A then w887499 sc g else 0) P - g.β / (2 * sc.T)) - (S ^ 7)⁻¹ * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z))) -
        (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z))) =
      (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (w681938 α).w067508) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hP => by rw [hγ P hP]
  rw [w640087] at w492350
  obtain ⟨hE, w951729⟩ := w593375.w917972.w849280 c₂' w088852 w333658 w055033 w578897 w302204 w190075 w298972 hST w174462 w846707 w342257
  have w823810 : 0 ≤ (∑ P ∈ Ps, Real.log P) :=
    Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have w718680 : ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (w887499 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) ≤
      ∑ P ∈ Ps, Real.log P * w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hb P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hgoal : ∑ P ∈ Ps, Real.log P * (w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) -
      (N : ℝ) * (∑ α ∈ A, (w681938 α).w067508)) = ∑ P ∈ Ps, Real.log P * w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) -
        (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (w681938 α).w067508)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hcast : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * (N : ℝ) := by push_cast; ring
  rw [hgoal, hcast]
  have w132949 := mul_le_mul_of_nonneg_left hE w823810
  have w759487 : (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (w681938 α).w067508) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (w887499 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (w681938 α).w067508)) = -((∑ P ∈ Ps, Real.log P) * ((N : ℝ) * ((Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) + (N : ℝ) * ((S ^ 7)⁻¹ * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z))) + (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * w887499 sc g * √((Fintype.card σ : ℝ) * z)) + (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (w887499 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) )) := by ring
  have w365541 : (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ)) * g.β / S ^ 4 = (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ) * g.β / S ^ 4) := by ring
  linarith

end w920300
