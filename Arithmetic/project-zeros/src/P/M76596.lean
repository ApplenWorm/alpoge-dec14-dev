module

public import P.M93831
public import P.M97508
public import P.M56721
public import P.M97350
public import P.M28623
public import P.M78664
public import P.M27568
public import P.M95918
public import P.M27767
public import P.M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466 w513466 w156733

set_option maxHeartbeats 800000 in
theorem w495518 (hH : w416668) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 3 ≤
        ∑ P ∈ Ps, Real.log P * (w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P A X) -
          N * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2)) := by
  obtain ⟨w432763, c₀, hG⟩ := w653444 hH
  obtain ⟨w719555, cN, w226095⟩ := w057263 hH 10
  obtain ⟨w175595, w513829⟩ := w860768 hH c₀ cN
  refine ⟨w432763 + 2 * w719555 + 33, w175595 + c₀ + cN + 1, ?_⟩
  intro c' hc' w hiso sc g S z hM σ _ _ N a q Ω _ hF J A Ps hPs X hX
  have w088852 : (100 : ℝ) ≤ S := hM.w297860.trans hM.w687568
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w874779 : sc.T ^ c' ≤ g.β := hM.w654594.2.2.2.1
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) w874779
  have w569273 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have w039739 : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => w569273 P
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    have hc : Fintype.card σ = 0 := Fintype.card_eq_zero
    have h0 : ∀ P : Nat.Primes, w.w726261 P (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω P ∅ X) = 0 := by
      intro P
      rw [w063723 w N J X]
      exact w384365 w P _
    simp [h0, hc]
  obtain ⟨α₀⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.w265841
  have w681562 : 1 ≤ N := by exact_mod_cast hN1
  have w690640 : (N : ℝ) ≤ sc.T := hF.w880545.trans (by
    calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have w568529 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with w357003
  have w406952 : M = (Fintype.card σ : ℝ) * N := by rw [w357003]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [w406952]; nlinarith
  have hNM : (N : ℝ) ≤ M := by rw [w406952]; nlinarith
  have w571516 : (A.card : ℝ) * N ≤ M := by
    rw [w406952]
    have : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    nlinarith
  have w154330 : Real.log sc.T ≤ z := by
    have w225238 : (1 : ℝ) ≤ Ω α₀ := by
      have w713276 : Ω α₀ ≠ 0 := fun h => by
        have hd := hF.w594112 α₀
        rw [h, zero_dvd_iff] at hd
        exact NeZero.ne (q α₀) hd
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr w713276
    have w097701 : sc.T ≤ q α₀ := calc
      sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) (by omega)
      _ = sc.T ^ c' * 1 := (mul_one _).symm
      _ ≤ sc.T ^ c' * Ω α₀ := by gcongr
      _ ≤ q α₀ := hF.w394479 α₀
    exact (Real.log_le_log (by linarith) w097701).trans (hF.w221366 α₀)
  have w055033 : z ≤ S := hM.w687568
  have w693202 : (100 : ℝ) ≤ z := hM.w297860
  have hnz : (sc.n : ℝ) ≤ z := hM.w804391
  have w347995 : Real.exp (g.K * g.η) ≤ 2 := hM.w419725
  have w368860 : g.η ≤ (z ^ 3)⁻¹ := hM.w551512
  set L : ℕ := ⌈S ^ 7⌉₊ with w842274
  have w831488 : S ^ 7 ≤ L := Nat.le_ceil _
  have w214926 : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS1
  have hL2 : (L : ℝ) ≤ 2 * S ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 7 by positivity)
    linarith
  have w362824 : S ^ 6 ≤ (L : ℝ) := (pow_le_pow_right₀ hS1 (by norm_num)).trans w831488
  have w724209 : (1 : ℝ) ≤ L := w214926.trans w831488
  have w445726 : (0 : ℝ) < L := by linarith
  have w313414 : 1 ≤ L := by exact_mod_cast w724209
  obtain ⟨sc', hn', hT', hY', w646646, hMN, w629490, w752278⟩ := w513829 c' (by omega) w sc g S z hM σ N a q Ω hF J L w831488 hL2
  set t := w887499 sc g with w709570
  have w846707 : 0 ≤ t := by
    simp only [w709570, w887499]
    have := g.w751549
    positivity
  have w342257 : t ≤ 2 * z * g.β := by
    simp only [w709570, w887499]
    have := g.w751549
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 := by gcongr
      _ = 2 * z * g.β := by ring
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have w378092 : ∀ (l : Fin L) α, w849085 sc.n (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 ∧
      g.w616240 (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 ∧
      ∀ m μ, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 m μ ≤ 1 :=
    fun l α => w584276 (J α).w321324 (hF.tiles α) (hθ l)
  have hqc : ∀ k : ℕ, k ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q α := by
    intro k hk α
    have w813904 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
    have w462571 : (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w813904 hk
    rcases le_or_gt 0 (sc.Y ^ sc.n) with w597482 | w597482
    · exact le_trans (mul_le_mul_of_nonneg_left w462571 w597482) (hF.w131027 α)
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg w597482.le (by positivity)
      exact this.trans (Nat.cast_nonneg _)
  have w948087 : ∀ l : Fin L,
      Frame c' sc' g S z N (fun α => (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324) q Ω :=
    fun l => ⟨hF.card_le, hF.w265841, by rw [hT']; exact hF.w880545, fun α => (w378092 l α).2.1,
      by rw [hY', hn', hT']; exact hF.w131027, hF.w221366, hF.w594112, by rw [hT']; exact hF.w394479,
      by rw [hT']; exact hF.w535265⟩
  have htd : w887499 sc' g = t := by simp only [w709570, w887499, hn']
  have w570596 : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc'.T := by rw [hT']; exact hPs
  let ν : v746865.v001272 w.A := ⟨Ps, fun P => (w.A.pl P).v885041 (w.v017853 N t Ω P A X),
    fun P => ((w.A.pl P).w453492 (w.v017853 N t Ω P A X) (w.v017853 N t Ω P A X)).2.1⟩
  have hbs : ∀ y : w.A.M.F, w228578 ν y = ∑ P ∈ Ps, Real.log P * w.w726261 P y (w.v017853 N t Ω P A X) :=
    fun y => rfl
  set w349104 := ∑ P ∈ Ps, Real.log P with w136616
  have w816495 : ∀ l : Fin L, -(2 * M * g.β * S ^ w432763) - w349104 * M * g.β / S ^ 4 ≤
      w228578 ν (w.w300709 N (fun α => w629490 α l) X) -
        w349104 * (N * ∑ α ∈ A, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508) := by
    intro l
    have h := hG c' (by omega) w hiso sc' g S z w646646 σ N
      (fun α => w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)) q Ω (w948087 l) (fun α i => rfl)
      (fun α i => by rw [hn']; exact w017413 _ _ _ _ _) (fun α => w629490 α l) A Ps w570596 X hX
    rw [htd] at h
    have e : ∑ P ∈ Ps, Real.log P * (w.w726261 P (w.w300709 N (fun α => w629490 α l) X) (w.v017853 N t Ω P A X) -
        N * ∑ α ∈ A, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508) =
        w228578 ν (w.w300709 N (fun α => w629490 α l) X) -
          w349104 * (N * ∑ α ∈ A, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508) := by
      rw [hbs, w136616, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => by ring
    linarith
  have w773502 : ∀ l : Fin L, w.v090508 (w.w300709 N (fun α => w629490 α l) X) (2 * N * S ^ w719555)
      (2 * N * g.β * S ^ w719555) (2 * Real.sqrt N * (S ^ 10)⁻¹) := by
    intro l
    exact w226095 w sc' g S z hMN σ hF.card_le _ (fun α => (w378092 l α).2.1) q
      (by rw [hY', hn', hT']; exact hqc cN (by omega)) hF.w221366 (fun α => w629490 α l) N w681562
      (by rw [hT']; exact w690640) X hX
  have w333658 : (0 : ℝ) < z := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w814361 : (0 : ℝ) < g.β := g.w751549
  have w132038 : ∀ P ∈ Ps, (w.v017853 N t Ω P A X).v463997 = 0 ∧
      w225675 (w.v017853 N t Ω P A X) ≤ 4 * S ^ 2 * g.β * Real.sqrt M := by
    intro P hP
    obtain ⟨h0, h1⟩ := w073469 w N w846707 Ω P A X hX hF.w221366
    refine ⟨h0, h1.trans ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have w011886 : Real.log P ≤ z := (Real.log_le_log (by linarith) (hPs P hP).2).trans w154330
    have w660186 : (N : ℝ) * A.card * (Real.log P + z) ≤ M * (2 * S) := by
      have h2 : Real.log P + z ≤ 2 * S := by linarith
      have h3 : 0 ≤ Real.log P + z := by linarith [w569273 P]
      calc (N : ℝ) * A.card * (Real.log P + z) = (A.card * N) * (Real.log P + z) := by ring
        _ ≤ M * (2 * S) := mul_le_mul w571516 h2 h3 (by linarith)
    have w344415 : Real.sqrt (2 * S) ≤ 2 * S := by
      calc Real.sqrt (2 * S) ≤ Real.sqrt ((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by linarith)
    calc t * Real.sqrt (N * A.card * (Real.log P + z)) ≤ (2 * z * g.β) * Real.sqrt (M * (2 * S)) :=
          mul_le_mul w342257 (Real.sqrt_le_sqrt w660186) (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * z * g.β) * (Real.sqrt M * Real.sqrt (2 * S)) := by rw [Real.sqrt_mul (by linarith)]
      _ ≤ (2 * S * g.β) * (Real.sqrt M * (2 * S)) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left w344415 (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 4 * S ^ 2 * g.β * Real.sqrt M := by ring
  have w895881 : w606687 ν ≤ w349104 * (4 * S ^ 2 * g.β * Real.sqrt M) := by
    have w082701 : w606687 ν = ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) v887503.o := by
      simp only [w606687, ν]
    rw [w082701, w136616, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP => ?_
    have hd : dist ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) v887503.o = w225675 (w.v017853 N t Ω P A X) := by
      rw [(w.A.pl P).w128974, w573395 (w132038 P hP).1]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (w132038 P hP).2 (w569273 P)
  have w888312 : 0 ≤ w606687 ν := w874321 ν
  have w522544 : (0 : ℝ) < (S ^ 10)⁻¹ := by positivity
  have hδ1 : (S ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hR1 : (1 : ℝ) ≤ 2 * N * S ^ w719555 := by
    have h1 : (1 : ℝ) ≤ N * S ^ w719555 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hS1)
    linarith
  have hsplit := w229510 w (Finset.univ : Finset (Fin L)) (N := L) (by simp)
    (fun l => w.w300709 N (fun α => w629490 α l) X) (fun l _ => w680418 w N _ X hX)
    (fun _ => 2 * N * g.β * S ^ w719555) (fun _ => 2 * Real.sqrt N * (S ^ 10)⁻¹) (fun l _ => w773502 l)
    w522544 hδ1 hR1 ν
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  obtain ⟨Y', w802602⟩ : ∃ Y', Y' = w381257 Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.w300709 N (fun α => w629490 α l) X :=
    ⟨_, rfl⟩
  obtain ⟨w128421, w485598⟩ : ∃ w128421, w128421 = w228578 ν (w381257 Finset.univ fun l : Fin L => w.w300709 N (fun α => w629490 α l) X) :=
    ⟨_, rfl⟩
  have w481431 : w228578 ν Y' = (L : ℝ)⁻¹ * w128421 := by
    have w876555 : Y' = (L : ℝ≥0)⁻¹ • w381257 Finset.univ (fun l : Fin L => w.w300709 N (fun α => w629490 α l) X) := by
      rw [w802602]; exact (w883580.w024786 _ _ _).symm
    rw [w876555, w485598, hbs, hbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h := (w.A.pl P).w110835 ((L : ℝ≥0)⁻¹) 0
      (w381257 Finset.univ (fun l : Fin L => w.w300709 N (fun α => w629490 α l) X)) ((w.A.pl P).v885041 (w.v017853 N t Ω P A X))
    rw [w560912.w352774] at h
    simp only [w178017.w726261]
    rw [h]
    push_cast
    ring
  have w780938 : (w.w300709 N J X).v463997 = 0 := w680418 w N J X hX
  have w904298 : Y'.v463997 = 0 := by
    rw [w802602]; exact w368507 w _ _ _ (fun l _ => w680418 w N _ X hX)
  have hlip : w228578 ν Y' - w228578 ν (w.w300709 N J X) ≤ dist (w.w300709 N J X) Y' * w606687 ν := by
    rw [hbs, hbs, ← Finset.sum_sub_distrib]
    show _ ≤ _ * ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) v887503.o
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h := w157526 (w.A.pl P) w780938 w904298 (ν.w907786 P)
    have h' := (abs_le.mp h).1
    simp only [w178017.w726261]
    have hl := w569273 P
    calc Real.log P * (w.A.pl P).b Y' ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) -
          Real.log P * (w.A.pl P).b (w.w300709 N J X) ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) =
          Real.log P * ((w.A.pl P).b Y' ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) -
            (w.A.pl P).b (w.w300709 N J X) ((w.A.pl P).v885041 (w.v017853 N t Ω P A X))) := by ring
      _ ≤ Real.log P * (dist (w.w300709 N J X) Y' * dist ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) v887503.o) :=
          mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le.mpr h') hl
      _ = dist (w.w300709 N J X) Y' * (Real.log P * dist ((w.A.pl P).v885041 (w.v017853 N t Ω P A X)) v887503.o) := by ring
  have hnr : dist (w.w300709 N J X) Y' ≤ Real.sqrt M / S ^ 6 := by
    have := w752278 X hX
    rw [← w802602] at this
    rw [w406952]
    exact this
  have w458178 : 0 ≤ g.η := g.w890138.le
  have w387727 : 0 ≤ 1 - g.η := by linarith [g.w551512]
  have w076856 : 0 ≤ Real.exp (g.K * g.η) - 1 := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) w458178
    linarith
  have w169087 : ∀ α, (L : ℝ) * (w942090 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) ≤
      ∑ l : Fin L, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508 := by
    intro α
    have hd := w060472 (g := g) (J α).w321324 (hF.tiles α) (J α).le_one w313414
    have w110546 := w807882 (g := g) (J α).w321324 (hF.tiles α) (J α).le_one
    rw [← Fin.sum_univ_eq_sum_range
      (fun l : ℕ => w942090 sc.n (w332241 g sc.n (a α) (((l : ℝ) + 1) / L)).w321324) L] at hd
    have hfg : (1 - g.η) * ∑ l : Fin L, w942090 sc.n (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 ≤
        ∑ l : Fin L, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => v088177.w284568 _ _
    have w326949 : 0 ≤ g.β * Real.exp (g.K * g.η) := mul_nonneg w814361.le (Real.exp_pos _).le
    have hε : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L ≤ 2 * z * g.β / S ^ 6 := by
      rw [div_le_div_iff₀ w445726 (pow_pos hS0 6)]
      have h1 : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) ≤ z * (g.β * 2) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left w347995 w814361.le) w326949 w333658.le
      calc (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) * S ^ 6 ≤ z * (g.β * 2) * S ^ 6 :=
            mul_le_mul_of_nonneg_right h1 (pow_pos hS0 6).le
        _ ≤ z * (g.β * 2) * L := mul_le_mul_of_nonneg_left w362824 (mul_nonneg w333658.le (by linarith))
        _ = 2 * z * g.β * L := by ring
    have w348618 : w942090 sc.n (a α) ≤ z * g.β := by
      have h1 : (sc.n : ℝ) * (g.β * (Real.exp (g.K * g.η) - 1)) ≤ z * (g.β * 1) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left (by linarith) w814361.le) (mul_nonneg w814361.le w076856) w333658.le
      linarith
    have w282593 : g.η * w942090 sc.n (a α) ≤ g.β / z ^ 2 := by
      calc g.η * w942090 sc.n (a α) ≤ g.η * (z * g.β) := mul_le_mul_of_nonneg_left w348618 w458178
        _ ≤ (z ^ 3)⁻¹ * (z * g.β) := mul_le_mul_of_nonneg_right w368860 (mul_nonneg w333658.le w814361.le)
        _ = g.β / z ^ 2 := by field_simp
    have hε0 : 0 ≤ (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) w326949) w445726.le
    set s := ∑ l : Fin L, w942090 sc.n (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 with hs
    set D := w942090 sc.n (a α) with hD
    set ε := (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L with w262948
    have w068228 : (L : ℝ) * (D - ε) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left hd w445726.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ w445726.ne', one_mul] at h1
      linarith
    have h2 : (1 - g.η) * ((L : ℝ) * (D - ε)) ≤ (1 - g.η) * s := mul_le_mul_of_nonneg_left w068228 w387727
    have h4 : (L : ℝ) * (g.η * D) ≤ L * (g.β / z ^ 2) := mul_le_mul_of_nonneg_left w282593 w445726.le
    have h5 : (L : ℝ) * ε ≤ L * (2 * z * g.β / S ^ 6) := mul_le_mul_of_nonneg_left hε w445726.le
    have w911673 : 0 ≤ (L : ℝ) * (g.η * ε) := mul_nonneg w445726.le (mul_nonneg w458178 hε0)
    linarith
  have w560031 : ∑ l : Fin L, w349104 * (N * ∑ α ∈ A, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508) -
      L * (2 * M * g.β * S ^ w432763 + w349104 * M * g.β / S ^ 4) ≤ ∑ l : Fin L, w228578 ν (w.w300709 N (fun α => w629490 α l) X) := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => w816495 l
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hswap : ∑ l : Fin L, w349104 * (N * ∑ α ∈ A, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508) =
      w349104 * (N * ∑ α ∈ A, ∑ l : Fin L, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap] at w560031
  have hA : (L : ℝ) * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) ≤
      ∑ α ∈ A, ∑ l : Fin L, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w067508 := by
    have h := Finset.sum_le_sum fun α (_ : α ∈ A) => w169087 α
    have e : ∑ α ∈ A, (L : ℝ) * (w942090 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) =
        L * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have w545927 : 0 ≤ w349104 * N := mul_nonneg w039739 (Nat.cast_nonneg N)
  have w357974 := mul_le_mul_of_nonneg_left hA w545927
  have w120135 : w349104 * N * (A.card * (2 * z * g.β / S ^ 6)) ≤ 2 * (w349104 * M * g.β / S ^ 5) := by
    calc w349104 * N * (A.card * (2 * z * g.β / S ^ 6)) = w349104 * (A.card * N) * (2 * z * g.β / S ^ 6) := by ring
      _ ≤ w349104 * M * (2 * S * g.β / S ^ 6) := by gcongr
      _ = 2 * (w349104 * M * g.β / S ^ 5) := by field_simp; try ring
  have w366840 := mul_le_mul_of_nonneg_left w120135 w445726.le
  have w234552 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have w542420 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have w708310 : Real.sqrt N ≤ Real.sqrt M := Real.sqrt_le_sqrt hNM
  have hdt : dist (w.w300709 N J X) Y' * w606687 ν ≤ 4 * (w349104 * M * g.β / S ^ 4) := by
    calc dist (w.w300709 N J X) Y' * w606687 ν ≤ (Real.sqrt M / S ^ 6) * (w349104 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul hnr w895881 w888312 (by positivity)
      _ = 4 * (w349104 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 4) := by field_simp; try ring
      _ = 4 * (w349104 * M * g.β / S ^ 4) := by rw [w234552]
  have w226722 : 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * w606687 ν ≤
      L * (48 * (w349104 * M * g.β / S ^ 8)) := by
    have hk : 2 * Real.sqrt N + 4 ≤ 6 * Real.sqrt M := by linarith
    have hpre : 0 ≤ 2 * (L : ℝ) * (S ^ 10)⁻¹ := by positivity
    calc 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * w606687 ν =
          (2 * L * (S ^ 10)⁻¹) * (2 * Real.sqrt N + 4) * w606687 ν := by ring
      _ ≤ (2 * L * (S ^ 10)⁻¹) * (6 * Real.sqrt M) * (w349104 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hpre) w895881 w888312 (by positivity)
      _ = L * (48 * (w349104 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 8)) := by field_simp; try ring
      _ = L * (48 * (w349104 * M * g.β / S ^ 8)) := by rw [w234552]
  have w072677 := mul_le_mul_of_nonneg_left (w017416 w719555 w088852 hN1 w690640 w154330 w055033 w724209 hL2) w445726.le
  have w836084 : (L : ℝ) * w228578 ν Y' = w128421 := by rw [w481431, ← mul_assoc, mul_inv_cancel₀ w445726.ne', one_mul]
  rw [← w485598] at hsplit
  have w970472 := w989146 w432763 w719555 w088852 (Nat.cast_nonneg N) hNM w195375
  have w686054 := w614339 (Λ := w349104) (M := M) (β := g.β) w088852 (by positivity)
  have w161736 : ∑ P ∈ Ps, Real.log P * (w.w726261 P (w.w300709 N J X) (w.v017853 N t Ω P A X) -
      N * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2)) =
      w228578 ν (w.w300709 N J X) - w349104 * (N * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2)) := by
    rw [hbs, w136616, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [w161736]
  have w492654 := mul_le_mul_of_nonneg_left (hlip.trans hdt) w445726.le
  have w751357 := mul_le_mul_of_nonneg_left (add_le_add w970472 w686054) w445726.le
  have key : (L : ℝ) * (-(2 * M * g.β * S ^ (w432763 + 2 * w719555 + 33)) - w349104 * M * g.β / S ^ 3) ≤
      L * (w228578 ν (w.w300709 N J X) - w349104 * (N * ∑ α ∈ A, (w942090 sc.n (a α) - g.β / z ^ 2))) := by
    linarith
  exact le_of_mul_le_mul_left key w445726

end w920300

end
