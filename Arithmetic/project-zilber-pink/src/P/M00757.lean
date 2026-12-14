module
public import P.M09036
public import P.M59638
public import P.M74610
public import P.M83297
public import P.M14173
public import P.M13347
public import P.M69743
public import P.M68529
public import P.M09873
public import P.M44968

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

private theorem w386894 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)
    (w501155 : L ≃ₐ[ℚ] L) {q q' : ℕ} (U : w131897 → w778835 w.D q) (Y : w131897 → w778835 w.D q') (π : 𝓞 L) :
    w.w425505 w501155 U (fun o => -(π * w.w623945 w501155 Y o)) =
      fun ω => U ω - w909024 (w.v072991 w501155) q (π * w136914 (w.v072991 w501155) (Y ω)) := by
  funext ω j
  simp [w251105, w909024, sub_eq_add_neg]

private theorem w810841 (sc : w816080) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
  linarith [(sc.w694196 P hP).2]

private theorem w060699 {c : ℕ} {sc : w816080} {g : w566519} (hR : w111917 c sc g) : sc.T ≤ g.β * sc.T := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hR.2.2.2.1
  nlinarith

private theorem w091958 {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (hR : w111917 c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w813904 : 1 ≤ g.β * sc.T := w857782.trans (w060699 hR)
  have hY : 0 ≤ sc.Y ^ sc.n := pow_nonneg (zero_le_one.trans (w810841 sc)) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 hcc) hY).trans hq

private theorem w742293 {x y T : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hT : 0 ≤ T) :
    w176568 x T ≤ w176568 y T := by
  unfold w176568
  apply Real.sqrt_le_sqrt
  have hb : Real.binEntropy x ≤ Real.binEntropy y :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by norm_num; linarith⟩ ⟨hx.trans hxy, by norm_num; linarith⟩ hxy
  have := mul_le_mul_of_nonneg_right hxy hT
  linarith

private theorem w568124 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 3 * √x := by
  have hb := w423174 h0 h1
  have hr : x ^ ((3 : ℝ) / 4) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    rcases h0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
  linarith

private theorem w084055 {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    w176568 τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have w404670 : 0 < T := by linarith
  set u : ℝ := (T ^ 10)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have w462345 : (T ^ 40)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [w462345] at hτ
  have w957931 : 100 ≤ T ^ 10 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have w070823 : u ^ 2 * T ≤ 1 / 60 := by
    have w164070 : u ^ 2 * T = (T ^ 19)⁻¹ := by
      rw [hu]; field_simp
    rw [w164070]
    have : (60 : ℝ) ≤ T ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact this)
  have hτ1 : τ ≤ 1 := by nlinarith [pow_le_pow_left₀ hu0.le hu1 4]
  have hsq : √τ ≤ 6 * u ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc τ ≤ 30 * u ^ 4 := hτ
      _ ≤ (6 * u ^ 2) ^ 2 := by nlinarith [pow_pos hu0 4]
  have w427748 : Real.binEntropy τ ≤ 18 * u ^ 2 := by
    have := w568124 h0 hτ1
    linarith
  have w745081 : τ * (2 * T) ≤ u ^ 2 := by
    calc τ * (2 * T) ≤ 30 * u ^ 4 * (2 * T) := mul_le_mul_of_nonneg_right hτ (by linarith)
      _ = u ^ 2 * (60 * (u ^ 2 * T)) := by ring
      _ ≤ u ^ 2 * 1 := by gcongr; linarith
      _ = u ^ 2 := by ring
  unfold w176568
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private theorem w584353 {T β s₀ k z e Φ F η : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (w532320 : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ s₀) (hs : s₀ ≤ β * T) (he : e = (T ^ 30)⁻¹) (w120671 : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) (hη : η = k * β / T ^ 3) :
    k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) + k * s₀ * (200 * k * e * T) + 3 * T * (k * s₀ * (2 * F)) ≤
      k * β / (2 * T) := by
  have w404670 : 0 < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  set A : ℝ := (T ^ 10)⁻¹ with hA
  have w671926 : 0 < A := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have w703266 : e ≤ A := by
    rw [he, hA]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have w453659 : A * T ^ 3 ≤ 1e-14 := by
    have h : A * T ^ 3 = (T ^ 7)⁻¹ := by rw [hA]; field_simp
    have h7 : (1e14 : ℝ) ≤ T ^ 7 := by
      calc (1e14 : ℝ) = 100 ^ 7 := by norm_num
        _ ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    rw [h]
    calc (T ^ 7)⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
      _ = 1e-14 := by norm_num
  have w229152 : A * T ^ 4 ≤ 1e-12 := by
    have h : A * T ^ 4 = (T ^ 6)⁻¹ := by rw [hA]; field_simp
    have w911673 : (1e12 : ℝ) ≤ T ^ 6 := by
      calc (1e12 : ℝ) = 100 ^ 6 := by norm_num
        _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    rw [h]
    calc (T ^ 6)⁻¹ ≤ (1e12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w911673
      _ = 1e-12 := by norm_num
  have w344415 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left w404670.le]; nlinarith
  have w881811 : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left w404670.le]
    nlinarith [mul_le_mul_of_nonneg_left hz w532320, mul_le_mul_of_nonneg_right hk w404670.le]
  have w813904 : 0 ≤ β * T := by positivity
  have w169657 : 0 ≤ k * (β * T) := mul_nonneg w532320 w813904
  have w099518 : k * s₀ ≤ k * (β * T) := mul_le_mul_of_nonneg_left hs w532320
  have w953443 : 0 ≤ k * s₀ := mul_nonneg w532320 hs0
  have h1 : k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) ≤
      k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by
    have w660186 : 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 ≤ 10000 * T * (6 * A) + 400 * A * T ^ 2 := by
      have a1 : √(2 * T) * (e + Φ) ≤ T * (6 * A) :=
        mul_le_mul w344415 (by linarith) (by linarith) w404670.le
      have a2 : e * T ^ 2 ≤ A * T ^ 2 := mul_le_mul_of_nonneg_right w703266 (by positivity)
      nlinarith
    have w096747 : 0 ≤ 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 := by
      have := Real.sqrt_nonneg (2 * T)
      have : 0 ≤ √(2 * T) * (e + Φ) := mul_nonneg this (by linarith)
      nlinarith [sq_nonneg T]
    calc _ ≤ k * (β * T) * (10000 * T * (6 * A) + 400 * A * T ^ 2) := mul_le_mul w099518 w660186 w096747 w169657
      _ = k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by ring
  have h2 : 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) ≤ k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by
    have w660186 : k * s₀ * (20 * e + 20 * Φ) ≤ k * (β * T) * (120 * A) :=
      mul_le_mul w099518 (by linarith) (by linarith) w169657
    have w018422 : 3 * T * η = k * β * (3 / T ^ 2) := by rw [hη]; field_simp
    calc 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) = 3 * T * η + 3 * T * (k * s₀ * (20 * e + 20 * Φ)) := by ring
      _ ≤ k * β * (3 / T ^ 2) + 3 * T * (k * (β * T) * (120 * A)) := by
          rw [w018422]; gcongr
      _ = k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by ring
  have h3 : k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) ≤ k * β * (2700 * (A * T ^ 2)) := by
    have a1 : k * (70 * e + 40 * Φ) ≤ k * (270 * A) := mul_le_mul_of_nonneg_left (by linarith) w532320
    have a2 : 10 * s₀ * √(k * z) ≤ 10 * (β * T) * T :=
      mul_le_mul (by linarith) w881811 (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ k * (270 * A) * (10 * (β * T) * T) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = k * β * (2700 * (A * T ^ 2)) := by ring
  have h4 : k * s₀ * (200 * k * e * T) ≤ k * β * (200 * (A * T ^ 3)) := by
    have a1 : 200 * k * e * T ≤ 200 * T * A * T := by
      have := mul_le_mul hk w703266 he0 w404670.le
      nlinarith
    calc _ ≤ k * (β * T) * (200 * T * A * T) := mul_le_mul w099518 a1 (by positivity) w169657
      _ = k * β * (200 * (A * T ^ 3)) := by ring
  have h5 : 3 * T * (k * s₀ * (2 * F)) ≤ k * β * (30 * (A * T ^ 2)) := by
    have a1 : k * s₀ * (2 * F) ≤ k * (β * T) * (10 * A) := mul_le_mul w099518 (by linarith) (by linarith) w169657
    calc _ ≤ 3 * T * (k * (β * T) * (10 * A)) := by gcongr
      _ = k * β * (30 * (A * T ^ 2)) := by ring
  have w751357 : 3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3) ≤ 1 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hx : (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) * (2 * T) =
        6 / T + 126180 * (A * T ^ 3) + 1200 * (A * T ^ 4) := by field_simp; ring
    rw [hx]
    have w911673 : 6 / T ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    nlinarith
  have w982945 : 0 ≤ k * β := mul_nonneg w532320 hβ.le
  calc _ ≤ k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) + k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) +
        k * β * (2700 * (A * T ^ 2)) + k * β * (200 * (A * T ^ 3)) + k * β * (30 * (A * T ^ 2)) := by
        linarith
    _ = k * β * (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) := by ring
    _ ≤ k * β * (1 / (2 * T)) := mul_le_mul_of_nonneg_left w751357 w982945
    _ = k * β / (2 * T) := by ring

theorem w061564 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : w416668 L)
    (hS : w555471 L) : ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g →
    ∀ (w501155 : L ≃ₐ[ℚ] L) (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → v088177 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).w098372 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (p : v921748 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T → NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (𝔫 : Ideal (𝓞 L)), 𝔫 ≠ ⊥ → 𝔫 ≤ Ideal.span {π} →
      (∀ α, sc.T ^ c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → ℝ) (w282358 : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ w282358) →
      0 ≤ w282358 → w282358 ≤ g.β * sc.T →
    ∀ (w052507 : σ → Type) [∀ α, Fintype (w052507 α)] [∀ α, Nonempty (w052507 α)] [∀ α, DecidableEq (w052507 α)],
      (∀ α, Real.log (Fintype.card (w052507 α)) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (w131897 → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, w369767 G → w521195 (r G)) ∧
      ∀ (X : ∀ α, w131897 → w778835 w.D (q α)) (Rx : ∀ α, w131897 → w052507 α) (G : w131897 → Θ),
        w369767 (v908891 (v908891 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).w464261 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) ≤
            (w.v485645 p).b (w.v377735 J X) ((w.v485645 p).v885041 ((w381257 Finset.univ fun α =>
              (s α).toNNReal • w851296 w.W
                (fun ω => (Ideal.Quotient.mk 𝔫 (w.w623945 w501155 (X α) ω), w847494 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G)) ∧
          w225675 ((w381257 Finset.univ fun α => (s α).toNNReal • w851296 w.W
                  (fun ω => (Ideal.Quotient.mk 𝔫 (w.w623945 w501155 (X α) ω), w847494 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G) ≤
            10 * w282358 * Real.sqrt (Fintype.card σ * z) ∧
          w225675 (r G) ≤ 10 * w282358 * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, w054493⟩ := w558934 L hS
  obtain ⟨cH, w644620⟩ := w953570 L hH cS
  refine ⟨cH + 12 * cS + 316, ?_⟩
  intro w sc g hR w501155 σ _ _ hcard S hf hi w473158 q _ z hq hqz w650175 J Ω w225238 w903043 w490497 p hP π w523401 w452736 w651083 w290002
    𝔫 w577662 w761613 w083451 s w282358 hs w630804 w631381 w055786 w052507 _ _ _ w483633
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w051453 : w.w451918 cH sc g := w178017.w451918.mono w (by omega) hR
  have hW : w.w809109 ^ 10 ≤ sc.T := hR.2.2.2
  have hc : w.w809109 ≤ sc.T := by
    rcases le_or_gt w.w809109 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hW
  have w142431 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hqz α).trans w650175
  have w006533 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q α := fun α => w091958 (by omega) hR.1 (hq α)
  obtain ⟨ST⟩ := w644620 w sc g w051453 w501155 σ hcard S hf hi w473158 q w006533 w142431 J p hP s hs
  set s₀ : ℝ≥0 := w282358.toNNReal with w899425
  have w068839 : (s₀ : ℝ) = w282358 := Real.coe_toNNReal _ w631381
  have hs₀ : ∀ α, s α ≤ s₀ := fun α => by rw [w068839]; exact w630804 α
  have w994217 : (s₀ : ℝ) ≤ g.β * sc.T := by rw [w068839]; exact w055786
  have hspec := w424864 ST s₀
  refine ⟨ST.w673210, inferInstance, inferInstance, w733106 ST s₀, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro X Rx G hU
  have hU' : w369767 (v908891 (v908891 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) := hU
  have hη : ∀ (U : ∀ α, w131897 → w778835 w.D (ST.w166199 α)) (w249891 : ∀ α, w131897 → w778835 w.D (ST.D α * ST.h ^ 2)),
      w369767 (fun ω α => (U α ω, w249891 α ω)) →
      dist ((w.v485645 p).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) U ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891))
        ((w.v485645 p).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - w909024 (w.v072991 w501155) (ST.w166199 α) (π * w136914 (w.v072991 w501155) (w249891 α ω))) ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891)) ≤ Fintype.card σ * g.β / sc.T ^ 3 := by
    intro U w249891 hUY
    have h := w054493 w sc g w501155 S hi q J p s ST w473158 hf hP hcard hs π w523401 w452736 w651083 w290002 U w249891 hUY
    have e : (fun α => w.w425505 w501155 (U α) fun o => -(π * w.w623945 w501155 (w249891 α) o)) =
        fun α ω => U α ω - w909024 (w.v072991 w501155) (ST.w166199 α) (π * w136914 (w.v072991 w501155) (w249891 α ω)) :=
      funext fun α => w386894 w w501155 (U α) (w249891 α) π
    rw [e] at h
    exact h
  obtain ⟨Y₀, X'', w494636, hXe, w359813⟩ :=
    w599624 ST w473158 hf hP hcard hs hs₀ w994217 hqz w650175 hW π w523401 w452736 w651083 w290002 hη _ _ G hU'
  have w319152 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w857782 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (w083451 α)
  have w196467 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α := by
    intro α
    have h1 := w490497 α
    have h2 := ST.w887420 α
    have h3 : sc.T ^ (cH + 12 * cS + 316) =
        sc.T ^ (12 * cS + 265) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hA : 0 < sc.T ^ (12 * cS + 265) := by positivity
    have hC : sc.T ≤ sc.T ^ (cH + 1) := le_self_pow₀ w857782 (by omega)
    have w286259 : (0 : ℝ) ≤ Ω α := Nat.cast_nonneg _
    have hB : 0 ≤ sc.T ^ 50 := by positivity
    rw [h3] at h1
    have h4 : (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) ≤ 2 * ST.D α := by
      have : sc.T ^ (12 * cS + 265) * ((Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1))) ≤
          sc.T ^ (12 * cS + 265) * (2 * ST.D α) := by nlinarith
      exact le_of_mul_le_mul_left this hA
    have h5 : (Ω α : ℝ) * sc.T ^ 50 * 100 ≤ (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) w286259
    nlinarith
  have w890221 := w822781 ST hc w473158 hf hP hcard hs hs₀ w994217 hqz w650175 π w523401 w452736 w651083 w290002 𝔫 w577662 w761613 Ω w225238
    w319152 w196467 w483633 _ _ G Y₀ X'' w494636 hXe
  have hnorm := w721969 ST w473158 hf hP hcard hs hs₀ w994217 hqz w650175 𝔫 Ω w225238 w483633 _ _ G hU'
  refine ⟨?_, by rw [← w068839]; exact hnorm.1, by rw [← w068839]; exact hnorm.2⟩
  have w169087 : ∀ α, (S α).w464261 (hi α) (s α) (p.1.P : ℕ) = s α * (w081091 sc.n (S α).w321324
      (w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        w604244 sc.n (w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) := by
    intro α
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold v088177.w464261
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.w751549 (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := lt_of_lt_of_le (div_pos g.w751549 (by linarith)) h1
      exact w015655.w706765 (S α) (hi α) hpos.le (p.1.P : ℕ) hpos sc.n (hf α)
  have w120671 : 0 ≤ w067262 ST := Real.sqrt_nonneg _
  have w499715 : 0 ≤ ST.w454187.τ := ST.w454187.w282656.le
  have w462345 : 0 < (sc.T ^ 40)⁻¹ := by positivity
  have w602228 : (sc.T ^ 40)⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 1000 : ℝ)⁻¹ = 1000 := by norm_num
      _ ≤ sc.T ^ 2 := by nlinarith
      _ ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
  have hΦ : w067262 ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold w067262
    rw [ST.w491744.2.2.2.2]
    have ht := ST.τ''.2.2.1
    calc w176568 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.w454187.τ) (2 * sc.T) ≤ w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) :=
          w742293 (by positivity) (by linarith) (by linarith) (by linarith)
      _ ≤ 5 * (sc.T ^ 10)⁻¹ := w084055 hT (by positivity) le_rfl
  have hF := w084055 hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hF0 : 0 ≤ w176568 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  have w032394 := w584353 hT g.w751549 (Nat.cast_nonneg _) hcard w650175 s₀.2 w994217 ST.e'' w120671 hΦ hF0 hF
    (η := Fintype.card σ * g.β / sc.T ^ 3) rfl
  have hsum : ∑ α, ((S α).w464261 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) =
      ∑ α, s α * (w081091 sc.n (S α).w321324 (w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        w604244 sc.n (w775606 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) -
          Fintype.card σ * g.β / (2 * sc.T) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [w169087]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  refine le_trans ?_ w890221
  have key : ∀ (A B w926895 E2 w209888 w608183 w248003 R : ℝ), A - w926895 - E2 - w209888 ≤ B → w926895 + E2 + w209888 + w608183 + w248003 ≤ R →
      A - R ≤ B - w608183 - w248003 := by
    intros; linarith
  exact key _ _ _ _ _ _ _ _ w359813 w032394

end w883580.Field.v690086
