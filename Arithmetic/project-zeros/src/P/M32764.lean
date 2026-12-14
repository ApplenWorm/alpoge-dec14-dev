module

public import P.M04716
public import P.M29208
public import P.M77031
public import P.M14861
public import P.M85071
public import P.M08832
public import P.M75958
public import P.M80473

@[expose] public section

namespace w920300

open Complex MeasureTheory w124839

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem w789340 (hq : w285283 sh) (w800729 : w883580.w909312 sh) (γ : ℝ) (ψ : G → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
      ∃ (K0 : ℕ) (A C1 : ℝ), ∀ ε δ w744651 : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
        ∃ T ≥ w744651, ∃ F w047994 w260135 : G → ℝ → ℝ,
          w553128 T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
          ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 ≤ C0 * (2 * ε * T) ∧
          (∀ τ u, F τ u = target γ ψ (2 * ε * T) T τ u + w047994 τ u + w260135 τ u) ∧
          (∀ τ, IntervalIntegrable (w047994 τ) volume 0 T ∧ IntervalIntegrable (w260135 τ) volume 0 T) ∧
          (∀ τ t, ‖w857576 T (w047994 τ) t‖ ≤ C0 * m * w089582 (2 * ε * T) T * β ∧
            (t ≠ 0 → ‖w857576 T (w047994 τ) t‖ ≤ C0 * m * w089582 (2 * ε * T) T / |t|)) ∧
          (∀ τ t, ‖w857576 T (w260135 τ) t‖ ≤ C0 * (1 + |γ|) * w089582 (2 * ε * T) T / m ∧
            (t ≠ 0 → ‖w857576 T (w260135 τ) t‖ ≤ C0 * (1 + |γ|) * w089582 (2 * ε * T) T / |t|)) ∧
          w417772 sh K0 T (w334233 F) ≤
            w917169 T (w334233 F) * v296260 T (w334233 F) / Fintype.card G +
              A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
                  δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  refine ⟨1100 * ((Fintype.card G : ℝ) + 1), by positivity, ?_⟩
  intro m β hm w814361 w116073
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have w220255 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have w786730 : β ≤ 1 / 16 := by
    refine w116073.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c1, hc1, C1, K0, w290141⟩ := hq β w814361 (by linarith)
  refine ⟨K0, 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1), C1, ?_⟩
  intro ε δ w744651 hε w222114 hδ
  obtain ⟨T, w414016, η, hη, w333829, φ, w316684, w836293, w584886, hQ⟩ :=
    w290141 ε hε (by linarith) δ hδ (max w744651 (1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2))
  have w715041 : w744651 ≤ T := le_trans (le_max_left _ _) w414016
  have w479972 : 1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2 ≤ T := le_trans (le_max_right _ _) w414016
  have w823810 : 0 ≤ Real.log (1 / ε + 1) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have w619698 : 0 < 1 / (2 * ε) := by positivity
  have w944431 : 2 ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have hu0 : 1 ≤ 2 * ε * T := by
    have h1 : 1 / (2 * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have w648977 : 4 * Real.log (1 / ε + 1) ≤ T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / (m : ℝ) := ⟨_, rfl⟩
  have w647932 : 0 < Δ := by rw [hΔ]; positivity
  have w289730 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have w564350 : 4 * β ≤ Δ := by
    rw [hΔ]
    have h1 : β ≤ 1 / (4 * m) := w116073
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hm0]
    linarith
  have w578534 : (m : ℝ) = 1 / Δ := by rw [hΔ, one_div_one_div]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊T / Δ⌋₊ - 1 := ⟨_, rfl⟩
  have w133685 : 1 ≤ ⌊T / Δ⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ w647932]
    linarith
  have hRT : (R : ℝ) * Δ ≤ T := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub w133685]; ring
    have h2 : (⌊T / Δ⌋₊ : ℝ) * Δ ≤ T := by
      have := Nat.floor_le (show 0 ≤ T / Δ by positivity)
      rwa [le_div_iff₀ w647932] at this
    nlinarith
  have hTR : T ≤ ((R : ℝ) + 2) * Δ := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub w133685]; ring
    have h2 := Nat.lt_floor_add_one (T / Δ)
    rw [div_lt_iff₀ w647932] at h2
    nlinarith
  have hM1 : 1 ≤ w089582 (2 * ε * T) T := by
    unfold w089582
    have h5 : (5 : ℝ) ≤ 1 + T / (2 * ε * T) := by
      rw [show T / (2 * ε * T) = 1 / (2 * ε) by field_simp]
      rw [le_div_iff₀ (by positivity)] at *
      have : 4 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hl : 1 ≤ Real.log (1 + T / (2 * ε * T)) := by
      have w911673 : (1 : ℝ) ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact w911673.trans (Real.log_le_log (by norm_num) h5)
    nlinarith
  have w353262 := fun τ : G => w124839.w156273 hψ (u0 := 2 * ε * T) (T := T) (Δ := Δ) (β := β)
    (R := R) τ hu0 w647932 w289730 w814361 hRT hTR hM1
    (w124839.w129880 φ η β ε T Δ τ) (w124839.w276257 φ η β ε T Δ γ ψ τ)
    (fun r => w124839.w901869 η β (w124839.w796365 φ ε T Δ τ r))
    (fun r => div_nonneg
      (intervalIntegral.integral_nonneg (by nlinarith) fun u _ =>
        ((w124839.w533627 hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) w404670.le τ).2.1 u).1)
      (intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        ((w124839.w989240 hη w333829 w564350 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (w316684 _ _ _ _).1) (fun k hk => w836293 _ _ _ _ hk)).2.1 u).1))
    (fun r => (w124839.w989240 hη w333829 w564350 (by linarith) (by positivity)
          (fun k => (w316684 _ _ _ _).1) (fun k hk => w836293 _ _ _ _ hk)).1)
    (fun r => (w124839.w989240 hη w333829 w564350 (by linarith) (by positivity)
          (fun k => (w316684 _ _ _ _).1) (fun k hk => w836293 _ _ _ _ hk)).2.1)
    (fun r => (w124839.w989240 hη w333829 w564350 (by linarith) (by positivity)
          (fun k => (w316684 _ _ _ _).1) (fun k hk => w836293 _ _ _ _ hk)).2.2.1)
    (fun r => (w124839.w989240 hη w333829 w564350 (by linarith) (by positivity)
          (fun k => (w316684 _ _ _ _).1) (fun k hk => w836293 _ _ _ _ hk)).2.2.2.2.1)
    (fun r => (w124839.w989240 hη w333829 w564350 (by linarith) (by positivity)
          (fun k => (w316684 _ _ _ _).1) (fun k hk => w836293 _ _ _ _ hk)).2.2.2.2.2.1)
    (fun r => (w124839.w989240 hη w333829 w564350 (by linarith) (by positivity)
          (fun k => (w316684 _ _ _ _).1) (fun k hk => w836293 _ _ _ _ hk)).2.2.2.2.2.2.1)
    (fun r hr => by
      have w287887 : (r : ℝ) * Δ ≤ T := by
        have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
        nlinarith
      obtain ⟨-, -, -, -, -, w416028, -, -⟩ := w124839.w277506 (φ := φ) (c1 := c1) hη w333829
        w786730 hε w222114 hc1 w647932 hu0 w648977 w316684 w584886 w287887 τ
      have w749115 := (w124839.w989240 hη w333829 w564350 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (w316684 τ ⌊(r : ℝ) * Δ⌋₊ (w124839.w692613 ε T Δ r) k).1)
          (fun k hk => w836293 τ ⌊(r : ℝ) * Δ⌋₊ (w124839.w692613 ε T Δ r) k hk)).2.2.2.2.2.1
      have hI : 0 < ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, w124839.w129880 φ η β ε T Δ τ r u :=
        lt_of_lt_of_le (by positivity) w749115
      show (w124839.w276257 φ η β ε T Δ γ ψ τ r) * _ = _
      unfold w124839.w276257
      exact div_mul_cancel₀ _ hI.ne')
  have w424931 := fun τ : G => w124839.w617986 hψ (γ := γ) hu0 w647932 (by linarith) hRT hTR τ
  have w802162 := fun τ : G => w124839.w533627 hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) w404670.le τ
  refine ⟨T, w715041, w077366 φ η β ε T Δ γ ψ R,
    fun τ u => w077366 φ η β ε T Δ γ ψ R τ u - w124839.w211789 γ ψ (2 * ε * T) T Δ R τ u,
    fun τ u => w124839.w211789 γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨h1, h2, h3, -⟩ := w353262 τ
    exact ⟨h1, h2, h3⟩
  · intro τ u
    exact ((w353262 τ).2.2.2.1 u).1
  · calc ∑ τ : G, ∫ u in (0 : ℝ)..T, w077366 φ η β ε T Δ γ ψ R τ u ^ 2 ≤ ∑ τ : G, 512 * (2 * ε * T) :=
          Finset.sum_le_sum fun τ _ => (w353262 τ).2.2.2.2.1
      _ = (Fintype.card G : ℝ) * (512 * (2 * ε * T)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1100 * ((Fintype.card G : ℝ) + 1) * (2 * ε * T) := by nlinarith
  · intro τ u
    ring
  · intro τ
    have w730076 : ∀ u, 0 ≤ w077366 φ η β ε T Δ γ ψ R τ u ∧ w077366 φ η β ε T Δ γ ψ R τ u ≤ 16 :=
      fun u => (w353262 τ).2.2.2.1 u
    have w115941 := (w353262 τ).1
    obtain ⟨w022361, hPb, -, -, -⟩ := w424931 τ
    have htm := (w802162 τ).1
    have w744101 : Measurable (fun u => w077366 φ η β ε T Δ γ ψ R τ u - w124839.w211789 γ ψ (2 * ε * T) T Δ R τ u) := by
      have : (fun u => w077366 φ η β ε T Δ γ ψ R τ u - w124839.w211789 γ ψ (2 * ε * T) T Δ R τ u) =
          fun u => w077366 φ η β ε T Δ γ ψ R τ u - target γ ψ (2 * ε * T) T τ u -
            (w124839.w211789 γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u) := by
        funext u; ring
      rw [this]
      exact (w115941.sub htm).sub w022361
    constructor
    · refine w124839.w914678 w744101 (K := 22) (fun u => ?_) 0 T
      obtain ⟨w984677, h1b⟩ := w730076 u
      obtain ⟨w536068, h2b⟩ := abs_le.1 (hPb u)
      obtain ⟨h3a, w233372⟩ := (w802162 τ).2.1 u
      have h4 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      rw [abs_le]
      constructor <;> linarith
    · exact w124839.w914678 w022361 hPb 0 T
  · intro τ t
    obtain ⟨-, -, -, -, -, w388310, w440709⟩ := w353262 τ
    have w646646 : 0 ≤ w089582 (2 * ε * T) T := by linarith
    have hC : (128 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Fintype.card G := by positivity
      nlinarith
    have hmM : 0 ≤ (m : ℝ) * w089582 (2 * ε * T) T := by positivity
    constructor
    · refine (w388310 t).trans ?_
      rw [← w578534]
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hmM w814361.le)
      nlinarith
    · intro ht
      refine (w440709 t ht).trans ?_
      rw [← w578534]
      have hC' : (208 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
        have : (0 : ℝ) ≤ Fintype.card G := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hC' hmM
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      nlinarith
  · intro τ t
    obtain ⟨w022361, hPb, hPi, w584078, w403388⟩ := w424931 τ
    have hγ : 0 ≤ |γ| := abs_nonneg γ
    have hM := hM1
    have hcard : (0 : ℝ) ≤ Fintype.card G := by positivity
    constructor
    · refine (w124839.w716975 w404670.le
        (w124839.w914678 w022361 hPb 0 T) t).trans ?_
      refine hPi.trans ?_
      rw [show 1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * w089582 (2 * ε * T) T / (m : ℝ) =
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * w089582 (2 * ε * T) T) by
        rw [hΔ]; ring]
      have h1 : 8 * (1 + |γ|) * Δ * (1 + w089582 (2 * ε * T) T) ≤
          16 * (1 + |γ|) * (Δ * w089582 (2 * ε * T) T) := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8 * (1 + |γ|) * Δ by positivity)
        nlinarith
      have h2 : 16 * (1 + |γ|) * (Δ * w089582 (2 * ε * T) T) ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * w089582 (2 * ε * T) T) := by
        have : 0 ≤ (1 + |γ|) * (Δ * w089582 (2 * ε * T) T) := by positivity
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · intro ht
      refine (w124839.w759553 w404670.le w022361 w584078 (fun u _ => hPb u) ht).trans ?_
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      have h1 : 2 * (2 * 4 + (eVariationOn (fun u => w124839.w211789 γ ψ (2 * ε * T) T Δ R τ u -
          target γ ψ (2 * ε * T) T τ u) (Set.Icc 0 T)).toReal) ≤
          96 * (1 + |γ|) * w089582 (2 * ε * T) T := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 20 * (1 + |γ|) by positivity)
        nlinarith
      have h2 : 96 * (1 + |γ|) * w089582 (2 * ε * T) T ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * w089582 (2 * ε * T) T := by
        have : 0 ≤ (1 + |γ|) * w089582 (2 * ε * T) T := by positivity
        nlinarith
      exact h1.trans h2
  · exact w124839.w871785 (m := m) hm hΔ hη w333829 w116073 hRT hψ hε w222114 hc1 hδ hu0 w648977 w316684 w836293 w584886 hQ
      (fun τ u => (w353262 τ).2.2.2.1 u)

end w920300
