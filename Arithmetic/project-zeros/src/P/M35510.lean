module

public import P.M75958
public import P.M08832
public import P.M85071

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
theorem w791364 {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 C1 δ γ : ℝ} {ψ : G → ℂ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hη : 0 < η) (w333829 : η ≤ β) (w786730 : β ≤ 1 / 16) (w564350 : 4 * β ≤ Δ)
    (w289730 : Δ ≤ 1 / 4) (hε : 0 < ε) (w222114 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hu0 : 1 ≤ 2 * ε * T) (w648977 : 4 * Real.log (1 / ε + 1) ≤ T)
    (w316684 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (w836293 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (w584886 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ + Δ ≤ T) (τ : G)
    (w017495 : ∀ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊) :
    (∀ s : ℕ, 0 ≤ w276257 φ η β ε T Δ γ ψ τ r * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) ∧
      ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, w276257 φ η β ε T Δ γ ψ τ r * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) ≤ 1 ∧
      ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, w276257 φ η β ε T Δ γ ψ τ r * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
          ((w692613 ε T Δ r : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
              (C1 * Real.log (w692613 ε T Δ r) + δ * T) +
            w917169 T (w873002 η φ τ (w692613 ε T Δ r) s) *
              v296260 T (w873002 η φ τ (w692613 ε T Δ r) s) / Fintype.card G) ≤
        w831957 ε T Δ c1 ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
          ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
            ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
          (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by
  classical
  have w814361 : 0 < β := lt_of_lt_of_le hη w333829
  have hΔ : 0 < Δ := by linarith
  have w404670 : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  have w287887 : (r : ℝ) * Δ ≤ T := by linarith
  obtain ⟨hn1, hn2, w713276, w948015, w463900, w416028, w378092, w096779⟩ :=
    w277506 (φ := φ) (c1 := c1) hη w333829 w786730 hε w222114 hc1 hΔ hu0 w648977 w316684 w584886 w287887 τ
  have w774950 : ∀ k, 0 ≤ w796365 φ ε T Δ τ r k := fun k => (w316684 _ _ _ _).1
  have w095202 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → w796365 φ ε T Δ τ r k = 0 :=
    fun k hk => w836293 _ _ _ _ hk
  obtain ⟨w844297, w513270, w136683, w791827, w527667, w264211, w007098, w834938⟩ :=
    w989240 (a := (r : ℝ) * Δ) hη w333829 w564350 (by linarith) hr0 w774950 w095202
  obtain ⟨htm, w802162, -, -⟩ := w533627 hψ (γ := γ) (u0 := 2 * ε * T) (by linarith) w404670.le τ
  have w852844 : Real.exp (Δ / 2) ≤ 73 / 64 := by
    have h1 : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := le_abs_self (Real.exp (Δ / 2) - 1 - Δ / 2)
    nlinarith
  set n : ℝ := (w692613 ε T Δ r : ℝ) with hn
  set w499190 := w901869 η β (w796365 φ ε T Δ τ r) with w540015
  set N := w831957 ε T Δ c1 with w902749
  set b := 2 * ε * T / (2 * ε * T + r * Δ) with w860044
  set I := ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, w596893 η β ((r : ℝ) * Δ) Δ
    (w796365 φ ε T Δ τ r) u with w414730
  set W := ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u with w591657
  have w055743 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [w860044, div_le_one (by positivity)]; linarith
  have w143865 : 0 < n := lt_of_lt_of_le (Real.exp_pos _) w713276
  have w258206 : 1 ≤ n := le_trans (Real.one_le_exp (by positivity)) w713276
  have w595136 : 0 < N := by rw [w902749]; unfold w831957; positivity
  have w255548 : 0 < I := lt_of_lt_of_le (by positivity) w264211
  have w547309 : 0 ≤ W := intervalIntegral.integral_nonneg (by nlinarith) (fun u _ => (w802162 u).1)
  have hW : W ≤ 2 * b * Δ := by
    have hI : IntervalIntegrable (target γ ψ (2 * ε * T) T τ) MeasureTheory.volume
        ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun htm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      show ‖target γ ψ (2 * ε * T) T τ u‖ ≤ ‖(2 : ℝ)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (w802162 u).1]
      have h1 := (w802162 u).2
      have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      norm_num; linarith
    calc W ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * b := by
          refine intervalIntegral.integral_mono_on (by nlinarith) hI intervalIntegrable_const ?_
          intro u hu
          refine (w802162 u).2.trans ?_
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ b :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      _ = 2 * b * Δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcc : w276257 φ η β ε T Δ γ ψ τ r = W / I := rfl
  set cc := w276257 φ η β ε T Δ γ ψ τ r with w801675
  have w667389 : 0 ≤ cc := by rw [hcc]; exact div_nonneg w547309 w255548.le
  have w672325 : cc * w499190 ≤ 16 * b := by
    have h1 : w499190 * Δ ≤ 8 * I := by linarith [w264211]
    have h2 : cc * (w499190 * Δ) ≤ cc * (8 * I) := mul_le_mul_of_nonneg_left h1 w667389
    have h3 : cc * (8 * I) = 8 * W := by rw [hcc]; field_simp
    have h4 : cc * w499190 * Δ ≤ 16 * b * Δ := by linarith [h2, h3, hW]
    exact le_of_mul_le_mul_right h4 hΔ
  have w900171 : cc * n * c1 ≤ 16 * b * η := by
    have h1 : cc * (c1 * n) ≤ cc * (η * w499190) := mul_le_mul_of_nonneg_left w378092 w667389
    have h2 : cc * (η * w499190) = η * (cc * w499190) := by ring
    have h3 : η * (cc * w499190) ≤ η * (16 * b) := mul_le_mul_of_nonneg_left w672325 hη.le
    linarith
  have hw0 : ∀ s : ℕ, 0 ≤ cc * N * Real.exp ((s : ℝ) * η / 2) := fun s =>
    mul_nonneg (mul_nonneg w667389 w595136.le) (Real.exp_pos _).le
  have hsS : ∀ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, (r : ℝ) * Δ ≤ (s : ℝ) * η := by
    intro s hs
    unfold w341811 at hs
    exact (Finset.mem_filter.1 hs).2.1
  have w678015 : N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) =
      c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε) * Real.exp (Δ / 2) /
        (40 * b * η) := by
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add, w902749]
    unfold w831957
    field_simp
  have w836314 : ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc cc * N * ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2)
        ≤ cc * N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) :=
          mul_le_mul_of_nonneg_left w834938 (mul_nonneg w667389 w595136.le)
      _ = cc * (c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε)) *
            Real.exp (Δ / 2) / (40 * b * η) := by rw [mul_assoc cc N, w678015]; ring
      _ ≤ cc * (c1 * n) * Real.exp (Δ / 2) / (40 * b * η) := by
          gcongr
      _ ≤ 16 * b * η * Real.exp (Δ / 2) / (40 * b * η) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [w900171]) (Real.exp_pos _).le
      _ = 2 / 5 * Real.exp (Δ / 2) := by field_simp; ring
      _ ≤ 1 := by linarith
  refine ⟨hw0, w836314, ?_⟩
  have w203211 : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have w966046 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 := by
    have h1 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      mul_nonneg (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ δ * T := mul_nonneg hδ w404670.le
    linarith
  set X := |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 with w836095
  have w825919 : 0 ≤ Real.log n := Real.log_nonneg w258206
  have w220495 : ∀ s ∈ w341811 η β ((r : ℝ) * Δ) Δ,
      n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          w917169 T (w873002 η φ τ (w692613 ε T Δ r) s) *
            v296260 T (w873002 η φ τ (w692613 ε T Δ r) s) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) * X := by
    intro s hs
    obtain ⟨hcs, w462086, hci, w313433⟩ := w193393 hη hr0 w774950 w095202 hs (T := T) (by linarith)
    have w890153 : ∀ τ' u, w873002 η φ τ (w692613 ε T Δ r) s τ' u =
        if τ = τ' then w697876 η (w796365 φ ε T Δ τ r) s u else 0 := by
      intro τ' u
      unfold w873002
      by_cases h : τ = τ'
      · subst h
        rw [if_pos rfl, if_pos rfl, w017495 s hs]
        rfl
      · rw [if_neg h, if_neg h]
    have w802460 : w917169 T (w873002 η φ τ (w692613 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u * Real.exp (-u) := by
      unfold w917169
      simp_rw [w890153]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    have w247499 : v296260 T (w873002 η φ τ (w692613 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u := by
      unfold v296260
      simp_rw [w890153]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    rw [w802460, w247499]
    have w260678 : 0 ≤ ∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u :=
      intervalIntegral.integral_nonneg w404670.le (fun u _ => w462086 u)
    have w267202 : 0 ≤ ∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg w404670.le (fun u _ => mul_nonneg (w462086 u) (Real.exp_pos _).le)
    have w308160 : 0 ≤ η * w499190 := by positivity
    have w162504 : 0 < Real.exp (-((s : ℝ) * η)) := Real.exp_pos _
    have hdiag : (∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u) ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) := by
      calc _ ≤ (Real.exp (-((s : ℝ) * η)) * (η * w499190)) * (η * w499190) :=
            mul_le_mul w313433 hci w260678 (by positivity)
        _ = Real.exp (-((s : ℝ) * η)) * (η * w499190) ^ 2 := by ring
        _ ≤ Real.exp (-((s : ℝ) * η)) * n ^ 2 := by
            gcongr
        _ = _ := by ring
    have w568529 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have w574629 : (∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, w697876 η (w796365 φ ε T Δ τ r) s u) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) :=
      (div_le_self (mul_nonneg w267202 w260678) w568529).trans hdiag
    have w032394 : C1 * Real.log n ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) w825919).trans
        (mul_le_mul_of_nonneg_left w463900 (abs_nonneg _))
    have hne2 : 0 ≤ n ^ 2 * Real.exp (-((s : ℝ) * η)) := by positivity
    have := mul_le_mul_of_nonneg_left (show C1 * Real.log n + δ * T ≤
      |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T by linarith) hne2
    have w354342 : n ^ 2 * Real.exp (-((s : ℝ) * η)) * X = n ^ 2 * Real.exp (-((s : ℝ) * η)) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T) +
          n ^ 2 * Real.exp (-((s : ℝ) * η)) := by rw [w836095]; ring
    linarith [this, w574629, w354342]
  have w234599 : ((w341811 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
      ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun s hs =>
      Real.exp_le_exp.2 (by linarith [hsS s hs])
  have hcard : ((w341811 η β ((r : ℝ) * Δ) Δ).card : ℝ) ≤ Δ / η * Real.exp (Δ / 2) := by
    have h1 := w234599.trans w834938
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add] at h1
    have h2 : 0 < Real.exp ((r : ℝ) * Δ / 2) := Real.exp_pos _
    have h3 : ((w341811 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
        (Δ / η * Real.exp (Δ / 2)) * Real.exp ((r : ℝ) * Δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 h2
  have w823576 : ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) ≤
      Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    calc _ ≤ (w341811 η β ((r : ℝ) * Δ) Δ).card • Real.exp (-((r : ℝ) * Δ / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ fun s hs => Real.exp_le_exp.2 (by linarith [hsS s hs])
      _ = ((w341811 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp (-((r : ℝ) * Δ / 2)) :=
          nsmul_eq_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have w238992 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
      Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)) := by
    have h1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
        b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
          Real.exp (-((r : ℝ) * Δ / 2)) := by gcongr
    have h2 : Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
        Real.exp (-((r : ℝ) * Δ / 2)) = Real.exp (ε * T) * b ^ 2 / ε *
          (Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) +
            b * Real.exp (-((r : ℝ) * Δ / 2)) := by ring
    rw [h3, h2, mul_one] at h1
    have h4 : b * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Real.exp (-((r : ℝ) * Δ / 2)) := by
      have := Real.exp_pos (-((r : ℝ) * Δ / 2))
      nlinarith
    linarith
  have w972634 : N * Δ / c1 * (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) =
      N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) := by
    rw [Real.exp_neg (ε * T), w902749]
    unfold w831957
    field_simp
  have w378720 : cc * n ≤ 16 * b * η / c1 := by rw [le_div_iff₀ hc1]; linarith [w900171]
  have w307765 : 0 ≤ N * n * X * (Δ / η) * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    positivity
  have w562429 : cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) ≤
      N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
    calc cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)))
        = (cc * n) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := by ring
      _ ≤ (16 * b * η / c1) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := mul_le_mul_of_nonneg_right w378720 w307765
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) * (b * n * Real.exp (-((r : ℝ) * Δ / 2))) := by
          field_simp
      _ ≤ 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) := by
          gcongr
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1 *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)))) := by ring
      _ = 16 * Real.exp (Δ / 2) * X * (N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2)))) := by rw [w972634]
      _ = (640 * Real.exp (Δ / 2)) * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by ring
      _ ≤ 730 * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
          gcongr
          linarith
      _ = _ := by ring
  calc ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
        (n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          w917169 T (w873002 η φ τ (w692613 ε T Δ r) s) *
            v296260 T (w873002 η φ τ (w692613 ε T Δ r) s) / Fintype.card G)
      ≤ ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
          (n ^ 2 * Real.exp (-((s : ℝ) * η)) * X) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (w220495 s hs) (hw0 s)
    _ = cc * N * (n ^ 2 * X) * ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η)) =
            Real.exp (-((s : ℝ) * η / 2)) := by rw [← Real.exp_add]; ring_nf
        calc _ = cc * N * (n ^ 2 * X) * (Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η))) := by
              ring
          _ = _ := by rw [h]
    _ ≤ cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) :=
        mul_le_mul_of_nonneg_left w823576 (by positivity)
    _ ≤ _ := w562429

end w920300.w124839
