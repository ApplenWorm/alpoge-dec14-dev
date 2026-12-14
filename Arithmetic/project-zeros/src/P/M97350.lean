module

public import P.M56721
public import P.M97274
public import P.M53766
public import P.M01786
public import P.M17259
import P.M04793
import P.M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w513466

open w883580 w357961 w357961.w080701 w903466

private theorem w655823 (g : w566519) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.w158275 i := by
  simp only [w566519.w158275, Set.mem_Ioc, le_refl, and_true]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) g.w890138)) g.w751549

private theorem w646606 {g : w566519} {a : ℕ → ℝ → ℝ≥0} (ht : g.w616240 a) (m : ℕ) :
    a m = fun μ => ∑ i ∈ Finset.range g.K,
      (g.w158275 i).indicator (fun _ => a m (g.β * Real.exp ((i + 1) * g.η))) μ := by
  funext μ
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ]
      exact ht.1 m i hi μ hμ _ (w655823 g i)
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (w566519.w706957 g (Ne.symm hji)) hμ) _
    · intro hi'
      exact absurd (Finset.mem_range.2 hi) hi'
  · push_neg at h
    rw [ht.2 m μ h]
    exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i (Finset.mem_range.1 hi)) _).symm

private theorem w330787 {g : w566519} {a : ℕ → ℝ → ℝ≥0} (ht : g.w616240 a) (m : ℕ) :
    Measurable (a m) := by
  rw [w646606 ht m]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

private theorem w099202 {g : w566519} {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) {b : ι → ℕ → ℝ → ℝ≥0}
    (ht : ∀ i, g.w616240 (b i)) : g.w616240 (fun m μ => ∑ i ∈ s, c i * b i m μ) := by
  constructor
  · intro m j hj μ hμ μ' hμ'
    exact Finset.sum_congr rfl fun i _ => by rw [(ht i).1 m j hj μ hμ μ' hμ']
  · intro m μ hμ
    exact Finset.sum_eq_zero fun i _ => by rw [(ht i).2 m μ hμ, mul_zero]

set_option maxHeartbeats 800000 in
theorem w860768 (hH : w416668) : ∀ c₀ w870404 : ℕ, ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' →
    ∀ (w : w178017) (sc : w816080) (g : w566519) (S z : ℝ), w698470 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (L : ℕ), S ^ 7 ≤ L → (L : ℝ) ≤ 2 * S ^ 7 →
    ∃ sc' : w816080, sc'.n = sc.n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ w698470 c₀ sc' g S z ∧ w698470 w870404 sc' g S z ∧
      ∃ w629490 : ∀ α (l : Fin L), w.w514595 sc' (q α) (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324,
      ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
        dist (w.w300709 N J X) (w381257 Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.w300709 N (fun α => w629490 α l) X) ≤
          Real.sqrt (Fintype.card σ * N) / S ^ 6 := by
  obtain ⟨cF, w922695⟩ := w251056 hH
  intro c₀ w870404
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = c₀ + w870404 + 4 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = r * cF := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = c₀ + w870404 + u + 1 := ⟨_, rfl⟩
  refine ⟨20 * (k + 2 * r + 3) + u + 30, ?_⟩
  intro c' hc' w sc g S z hM σ _ _ N a q Ω _ w617340 J L w831488 hL2
  obtain ⟨⟨⟨w251178, w665466⟩, hW⟩, w693202, w055033, hST, hnz, w998374, w825365, w354342, hη, w568790⟩ := hM
  obtain ⟨w880090, w526198, w762605, w212454, w439742, w144751, w227422, hWY⟩ := id hW
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w437034 : ∀ j, j ≤ c' → S ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hS1 hj).trans hST
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w240912 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h := w437034 3 (by omega)
    have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h' ⊢
    linarith
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w762605
  have w814361 : (0 : ℝ) ≤ g.β := by linarith
  have hX1 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w966046 : (0 : ℝ) < g.β * sc.T := by linarith
  have w018205 : ∀ j : ℕ, sc.T ^ j ≤ (g.β * sc.T) ^ j := fun j =>
    pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le hβ) j
  have w020792 : g.β * sc.T ^ r ≤ (g.β * sc.T) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by omega)) (pow_nonneg w404670.le r)
  have w815779 : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ u := by
    rw [hu, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg w814361 (pow_nonneg w404670.le r)) w020792 cF
  have w000959 : (sc.T ^ r) ^ cF ≤ sc.T ^ c' := by
    rw [← pow_mul, ← hu]
    exact pow_le_pow_right₀ w857782 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
  have w134757 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
  have w726002 : sc.lo ≤ sc.Y := (sc.w694196 P hP).1.trans (sc.w694196 P hP).2
  have w722820 : (1 : ℝ) ≤ sc.Y := le_trans (by norm_num) (w134757.trans (sc.w694196 P hP).2)
  have w146394 : Real.log sc.Y ≤ sc.T := by
    have h0 := Real.log_nonneg w722820
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
    nlinarith [sc.w746105]
  have w580807 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hS1) w831488
  have w262360 : (0 : ℝ) < L := by linarith
  have w789610 : 1 ≤ L := by exact_mod_cast w580807
  have w420806 : (L : ℝ) ≤ sc.T := by
    refine hL2.trans (le_trans ?_ (w437034 8 (by omega)))
    calc 2 * S ^ 7 ≤ S * S ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0.le 7)
      _ = S ^ 8 := by ring
  have w452776 : (L : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 w789610)
  have hee : sc.e ≤ (sc.T ^ r)⁻¹ := w251178.trans (inv_anti₀ (pow_pos w404670 r) (pow_le_pow_right₀ w857782 (by omega)))
  have w002358 : sc.T ≤ (g.β * sc.T) ^ k :=
    (le_mul_of_one_le_left w404670.le hβ).trans (le_self_pow₀ hX1 (by omega))
  have w506224 : (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ w404670 (le_self_pow₀ w857782 (by omega))
  have hτ' : sc.τ ≤ ((sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) (div_le_div_of_nonneg_right hee w404670.le) 4)
  have w827815 : ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T) ^ k * sc.T ^ r) ^ 20 ≤ ((g.β * sc.T) ^ k * (g.β * sc.T) ^ r) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg w966046.le k) (pow_nonneg w404670.le r))
            (mul_le_mul_of_nonneg_left (w018205 r) (pow_nonneg w966046.le k)) 20
      _ = (g.β * sc.T) ^ (20 * (k + r)) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.ω.Λ := w439742
  let sc' : w816080 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ r)⁻¹, τ := sc.τ, G := (g.β * sc.T) ^ k, lo := sc.lo,
      Y := sc.Y, w694196 := sc.w694196, w098468 := sc.w098468, w746105 := sc.w746105, w487912 := sc.w487912,
      w935568 := w002358, w126749 := inv_pos.2 (pow_pos w404670 r), w174030 := w506224, w282656 := sc.w282656, w840497 := hτ',
      w659948 := w827815 }
  have w160648 : ∀ j, j ≤ c₀ + w870404 → w698470 j sc' g S z := fun j hj =>
    { w654594 := ⟨⟨inv_anti₀ (pow_pos w404670 j) (pow_le_pow_right₀ w857782 (by omega)), w665466⟩,
        (w386538.w635123 hW w857782 (by omega) : w386538 j sc g sc.T)⟩
      w297860 := w693202, w687568 := w055033, w247389 := (pow_le_pow_right₀ hS1 (by omega)).trans hST, w804391 := hnz,
      w746105 := w998374, w755441 := w825365, w419725 := w354342, w551512 := hη,
      w919198 := pow_le_pow_right₀ hX1 (by omega) }
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have w378092 : ∀ α (l : Fin L),
      w849085 sc.n (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 ∧
      g.w616240 (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 ∧
      ∀ m μ, (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 m μ ≤ 1 := fun α l =>
    w584276 (J α).w321324 (w617340.tiles α) (hθ l)
  have hWr : w386538 cF sc' g (sc.T ^ r) := by
    have hXm : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ c' := w815779.trans (pow_le_pow_right₀ hX1 (by omega))
    refine ⟨w880090.trans (le_self_pow₀ w857782 (by omega)), w526198.trans (le_self_pow₀ w857782 (by omega)), w000959.trans w762605,
      hXm.trans w212454, hXm.trans w439742, w144751, fun P hP => ?_, hWY⟩
    obtain ⟨hl, hr'⟩ := w227422 P hP
    refine ⟨hl, hr'.trans ?_⟩
    have : (sc.T ^ c')⁻¹ ≤ ((sc.T ^ r) ^ cF)⁻¹ := inv_anti₀ (pow_pos (pow_pos w404670 r) cF) w000959
    gcongr
  have w451196 : ∀ α (l : Fin L),
      Nonempty (w.w514595 sc' (q α) (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324) := by
    intro α l
    have w020018 : sc.τ ≤ ((sc.T ^ r) ^ cF)⁻¹ := by
      have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; exact w857782)
      have hx : sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
      refine sc.w840497.trans ((pow_le_of_le_one (div_nonneg sc.w126749.le w404670.le) (hx.trans he1) (by norm_num)).trans
        (hx.trans (w251178.trans (inv_anti₀ (pow_pos (pow_pos w404670 r) cF) w000959))))
    have w190203 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    exact w922695 w sc' g (sc.T ^ r) (le_self_pow₀ w857782 (by omega)) le_rfl hWr
      (w815779.trans (pow_le_pow_right₀ hX1 (by omega))) w020018 w665466 _ (q α) (w378092 α l).1 (w378092 α l).2.1 (w378092 α l).2.2
      ((mul_le_mul_of_nonneg_left (w815779.trans (pow_le_pow_right₀ hX1 (by omega))) (pow_nonneg (by linarith) _)).trans
        (w617340.w131027 α))
      ((Real.log_le_iff_le_exp w190203).1 (J α).w221366)
  let w629490 : ∀ α (l : Fin L), w.w514595 sc' (q α) (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 :=
    fun α l => (w451196 α l).some
  have hee' : (sc.T ^ r)⁻¹ ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg w404670.le r)) (by linarith)
  have w092573 : 0 < 60 * (L : ℝ) * (sc.T ^ r)⁻¹ := mul_pos (by linarith) (inv_pos.2 (pow_pos w404670 r))
  have w831586 : 60 * (L : ℝ) * (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    have h3 : 60 * (L : ℝ) * sc.T ≤ sc.T ^ r := by
      calc 60 * (L : ℝ) * sc.T ≤ 60 * sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) w404670.le
        _ ≤ sc.T * sc.T * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) w404670.le) w404670.le
        _ = sc.T ^ 3 := by ring
        _ ≤ sc.T ^ r := pow_le_pow_right₀ w857782 (by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos w404670 r) w404670]
    linarith
  have w438600 : sc.τ ≤ (60 * (L : ℝ) * (sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le)
      (div_le_div_of_nonneg_right (hee.trans hee') w404670.le) 4)
  have w222472 : (max sc.G ((g.β * sc.T) ^ (k + r + 3)) / (60 * (L : ℝ) * (sc.T ^ r)⁻¹)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ (k + r + 3)) with h | h
    · rw [max_eq_right h]
      calc _ ≤ ((g.β * sc.T) ^ (k + r + 3) / (sc.T ^ r)⁻¹) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg w966046.le _) w092573.le)
              (div_le_div_of_nonneg_left (pow_nonneg w966046.le _) (inv_pos.2 (pow_pos w404670 r)) hee') 20
        _ ≤ ((g.β * sc.T) ^ (k + r + 3) * (g.β * sc.T) ^ r) ^ 20 := by
            rw [div_inv_eq_mul]
            exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg w966046.le _) (pow_nonneg w404670.le _))
              (mul_le_mul_of_nonneg_left (w018205 r) (pow_nonneg w966046.le _)) 20
        _ = (g.β * sc.T) ^ (20 * (k + 2 * r + 3)) := by ring
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
        _ ≤ sc.ω.Λ := w439742
    · rw [max_eq_left h]
      have w736210 : 0 ≤ sc.G := by linarith [sc.w935568]
      exact (pow_le_pow_left₀ (div_nonneg w736210 w092573.le)
        (div_le_div_of_nonneg_left w736210 sc.w126749 (hee.trans hee')) 20).trans sc.w659948
  let w063044 : w816080 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := 60 * (L : ℝ) * (sc.T ^ r)⁻¹, τ := sc.τ,
      G := max sc.G ((g.β * sc.T) ^ (k + r + 3)), lo := sc.lo, Y := sc.Y, w694196 := sc.w694196,
      w098468 := sc.w098468, w746105 := sc.w746105, w487912 := sc.w487912, w935568 := sc.w935568.trans (le_max_left _ _),
      w126749 := w092573, w174030 := w831586, w282656 := sc.w282656, w840497 := w438600, w659948 := w222472 }
  have w156406 : ∀ α, ∃ J' : w.w514595 w063044 (q α) (a α), J'.Y = (J α).Y := fun α =>
    w178017.w514595.v746314 w (J α) (sc' := w063044) rfl rfl rfl rfl le_rfl (hee.trans hee') (le_max_left _ _) le_rfl
      (J α).hat
  choose w206978 w337794 using w156406
  have w980654 : ∀ α m μ, ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 m μ ≤ 1 := by
    intro α m μ
    calc _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin L)), (L : ℝ≥0)⁻¹ * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((w378092 α l).2.2 m μ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ w452776]
  have w817782 : Real.log ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ≤ sc.T := by
    rw [div_inv_eq_mul]
    have h1 : (g.β * sc.T) ^ k * sc.T ^ r ≤ sc.Y := calc
      _ ≤ (g.β * sc.T) ^ k * (g.β * sc.T) ^ r := mul_le_mul_of_nonneg_left (w018205 r) (pow_nonneg w966046.le k)
      _ = (g.β * sc.T) ^ (k + r) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.lo := w212454
      _ ≤ sc.Y := w726002
    exact (Real.log_le_log (mul_pos (pow_pos w966046 k) (pow_pos w404670 r)) h1).trans w146394
  have w707638 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ max sc.G ((g.β * sc.T) ^ (k + r + 3)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ sc.T ^ 4 := by
      have w482157 : (L : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ w262360.le w420806 2
      calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ 10 ^ 5 * sc.T ^ 2 * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w482157 (by norm_num)) w404670.le
        _ = 10 ^ 5 * sc.T ^ 3 := by ring
        _ ≤ sc.T * sc.T ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w404670.le 3)
        _ = sc.T ^ 4 := by ring
    calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ sc.T ^ 4 * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg w966046.le k)
      _ ≤ (g.β * sc.T) ^ (r + 3) * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ w857782 (by omega)).trans (w018205 _)) (pow_nonneg w966046.le k)
      _ = (g.β * sc.T) ^ (k + r + 3) := by ring
  have w875129 : ∀ α, ∃ F : w.w514595 w063044 (q α) (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 m μ),
      ∀ V, F.Y V = w381257 Finset.univ fun l => (L : ℝ≥0)⁻¹ • (w629490 α l).Y V := by
    intro α
    exact w178017.w010814 w (sc := w063044) (Finset.univ : Finset (Fin L)) (N := L) (by simp) w789610
      (fun l => (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324) (fun _ => (L : ℝ≥0)⁻¹)
      (fun l => (w629490 α l).tow223076) (inv_pos.2 (pow_pos w404670 r)).le (fun l _ => (w378092 α l).1)
      (fun l _ => (w629490 α l).supp) (fun _ _ => inv_le_one_of_one_le₀ (by exact_mod_cast w789610))
      (w980654 α) (inv_pos.2 (pow_pos w404670 r))
      (by
        show (L : ℝ) * (sc.T ^ r)⁻¹ + 60 * (L : ℝ) * (sc.T ^ r)⁻¹ / 2 ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹
        have : 0 ≤ (L : ℝ) * (sc.T ^ r)⁻¹ := mul_nonneg w262360.le (inv_nonneg.2 (pow_nonneg w404670.le r))
        linarith)
      le_rfl (one_le_pow₀ hX1) w817782 (w420806.trans (by show sc.T ≤ Real.exp sc.T; linarith [Real.add_one_le_exp sc.T])) w707638
      (J α).hat (J α).w221366
  choose F hF using w875129
  have w812329 : ∀ α, g.w616240 (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 m μ) := fun α =>
    w099202 Finset.univ (fun _ => (L : ℝ≥0)⁻¹) fun l => (w378092 α l).2.1
  have hδ : ∀ α m μ, |((a α m μ : ℝ≥0) : ℝ) - ((∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 m μ : ℝ≥0) : ℝ)| ≤ (L : ℝ)⁻¹ := by
    intro α m μ
    have hx0 : (0 : ℝ) ≤ (a α m μ : ℝ) := NNReal.coe_nonneg _
    have hx1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    obtain ⟨h1, h2⟩ := w822214 w789610 hx0 hx1
    rw [Finset.sum_range] at h1 h2
    have w640775 : ((∑ l ∈ (Finset.univ : Finset (Fin L)),
        (L : ℝ≥0)⁻¹ * (w332241 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).w321324 m μ : ℝ≥0) : ℝ) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, (if (((l : ℕ) : ℝ) + 1) / L < (a α m μ : ℝ) then (1 : ℝ) else 0) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w379713 (J α).w321324 (w617340.tiles α) (hθ l)]
      split_ifs <;> simp
    rw [w640775, abs_sub_le_iff]
    constructor <;> linarith
  have w140591 : (sc.n : ℝ) * g.K * g.η ≤ S := by
    have w922698 : (1 : ℝ) ≤ z := by linarith
    have w333658 : (0 : ℝ) < z := by linarith
    have w808970 : z * (z ^ 3)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (pow_pos w333658 3)).2 (by rw [one_mul]; exact le_self_pow₀ w922698 (by norm_num))
    calc (sc.n : ℝ) * g.K * g.η ≤ z * S * (z ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul hnz w825365 (Nat.cast_nonneg _) w333658.le) hη g.w890138.le (mul_nonneg w333658.le hS0.le)
      _ = S * (z * (z ^ 3)⁻¹) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left w808970 hS0.le
      _ = S := mul_one S
  have hA : (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 13)⁻¹ := by
    have w009039 : ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 14)⁻¹ := by
      calc ((L : ℝ)⁻¹) ^ 2 ≤ ((S ^ 7)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 w262360.le) (inv_anti₀ (pow_pos hS0 7) w831488) 2
        _ = (S ^ 14)⁻¹ := by rw [inv_pow, ← pow_mul]
    calc (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ S * (S ^ 14)⁻¹ :=
          mul_le_mul w140591 w009039 (sq_nonneg _) hS0.le
      _ = (S ^ 13)⁻¹ := by
          rw [show (S ^ 14 : ℝ) = S * S ^ 13 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hB : 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T ≤ (S ^ 13)⁻¹ := by
    have w264161 : 48000 * S ^ 20 ≤ sc.T := by
      have h3 : (48000 : ℝ) ≤ S ^ 3 := by
        have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        norm_num at h'
        linarith
      calc 48000 * S ^ 20 ≤ S ^ 3 * S ^ 20 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0.le _)
        _ = S ^ 23 := by ring
        _ ≤ sc.T := w437034 23 (by omega)
    have w351038 : sc.T ^ 2 ≤ sc.T ^ r := pow_le_pow_right₀ w857782 (by omega)
    have w691372 : (S ^ 13)⁻¹ * S ^ 13 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hS0.ne')
    have hSn : 0 ≤ (S ^ 13)⁻¹ := inv_nonneg.2 (pow_nonneg hS0.le _)
    rw [show 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T = 24000 * L * sc.T / sc.T ^ r by ring,
      div_le_iff₀ (pow_pos w404670 r)]
    calc 24000 * (L : ℝ) * sc.T ≤ 24000 * (2 * S ^ 7) * sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) w404670.le
      _ = (S ^ 13)⁻¹ * (48000 * S ^ 20 * sc.T) := by linear_combination (-(48000 * S ^ 7 * sc.T)) * w691372
      _ ≤ (S ^ 13)⁻¹ * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w264161 w404670.le) hSn
      _ = (S ^ 13)⁻¹ * sc.T ^ 2 := by ring
      _ ≤ (S ^ 13)⁻¹ * sc.T ^ r := mul_le_mul_of_nonneg_left w351038 hSn
  refine ⟨sc', rfl, rfl, rfl, w160648 c₀ (by omega), w160648 w870404 (by omega), w629490, fun X hX => ?_⟩
  have w363308 : w.w300709 N J X = w.w300709 N w206978 X := by
    simp only [w178017.w300709, w178017.v377735, w337794]
  have hreg := w051459 w N L F w629490 (L : ℝ≥0)⁻¹ (fun α V => hF α V) X hX
  rw [w363308, ← hreg]
  have w220495 : ∀ w219224 : σ × Fin N, dist ((w206978 w219224.1).Y (X w219224)) ((F w219224.1).Y (X w219224)) ^ 2 ≤ 2 * (S ^ 13)⁻¹ := by
    intro w219224
    have w123109 : w369767 (X w219224) := (w834876.mp hX).1 w219224
    have h1 := w579261 w (w206978 w219224.1) (F w219224.1) w123109
    have h2 := w445450 (n := sc.n) (w330787 (w617340.tiles w219224.1))
      (w330787 (w812329 w219224.1)) (w617340.tiles w219224.1) (w812329 w219224.1) (J w219224.1).le_one
      (w980654 w219224.1) (hδ w219224.1)
    calc _ ≤ _ := h1
      _ ≤ (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 + 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T :=
          add_le_add h2 le_rfl
      _ ≤ (S ^ 13)⁻¹ + (S ^ 13)⁻¹ := add_le_add hA hB
      _ = 2 * (S ^ 13)⁻¹ := by ring
  have hsq : dist (w.w300709 N w206978 X) (w.w300709 N F X) ^ 2 ≤ Fintype.card σ * N * (2 * (S ^ 13)⁻¹) := by
    rw [w843679 w N w206978 F X hX]
    calc _ ≤ ∑ w133798 : σ × Fin N, 2 * (S ^ 13)⁻¹ := Finset.sum_le_sum fun w219224 _ => w220495 w219224
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have w109726 : 2 * (S ^ 13)⁻¹ ≤ (S ^ 12)⁻¹ := by
    have h2 : 2 * S⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS0]
      linarith
    calc 2 * (S ^ 13)⁻¹ = (S ^ 12)⁻¹ * (2 * S⁻¹) := by
          rw [show (S ^ 13 : ℝ) = S ^ 12 * S by ring, mul_inv]
          ring
      _ ≤ (S ^ 12)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hS0.le _))
      _ = (S ^ 12)⁻¹ := mul_one _
  have w221876 : 0 ≤ Real.sqrt (Fintype.card σ * N) / S ^ 6 := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hS0.le _)
  refine (pow_le_pow_iff_left₀ dist_nonneg w221876 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := hsq
    _ ≤ Fintype.card σ * N * (S ^ 12)⁻¹ := mul_le_mul_of_nonneg_left w109726 (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← pow_mul]

end w920300.w513466

end
