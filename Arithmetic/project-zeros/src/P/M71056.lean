module

public import P.M22798
import P.M24023
import P.M11483

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

private theorem w024010 {a a' b b' D w927134 Dc α γ M : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (w919429 : 0 ≤ w927134) (w058356 : 0 ≤ Dc) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hab : |a - b| ≤ α) (hab' : |a' - b'| ≤ α)
    (h1 : w927134 ≤ D) (h2 : D ≤ w927134 + γ) (h3 : |w927134 - Dc| ≤ 2 * α) (hM : a ≤ M) (hM' : a' ≤ M) (w378662 : w927134 ≤ a + a') :
    |(a ^ 2 + a' ^ 2 - D ^ 2) / 2 - (b ^ 2 + b' ^ 2 - Dc ^ 2) / 2| ≤ (α + γ) * (10 * M + 10 * α + 10 * γ) := by
  obtain ⟨w812807, w388925⟩ := abs_le.mp hab
  obtain ⟨w760868, w587919⟩ := abs_le.mp hab'
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have w646646 : 0 ≤ M := le_trans ha hM
  have e1 : |a ^ 2 - b ^ 2| ≤ α * (2 * M + α) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by linarith) hα
  have e2 : |a' ^ 2 - b' ^ 2| ≤ α * (2 * M + α) := by
    rw [show a' ^ 2 - b' ^ 2 = (a' - b') * (a' + b') by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a' + b')]
    exact mul_le_mul hab' (by linarith) (by linarith) hα
  have w694113 : |D ^ 2 - Dc ^ 2| ≤ (2 * α + γ) * (4 * M + 2 * α + γ) := by
    rw [show D ^ 2 - Dc ^ 2 = (D - Dc) * (D + Dc) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D + Dc)]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨w341140, w824796⟩ := abs_le.mp e1
  obtain ⟨w240154, w810077⟩ := abs_le.mp e2
  obtain ⟨w572148, w866182⟩ := abs_le.mp w694113
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hα w646646, mul_nonneg hα hα, mul_nonneg hα hγ, mul_nonneg hγ w646646,
    mul_nonneg hγ hγ]

private theorem w741377 (w : w883580.Field.v690086.w178017 L) (sd : w816080) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    (hH : H Z ≤ sd.T ^ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    (s • w851296 w.W Z).v463997 = 0 ∧
      w.v090508 (s • w851296 w.W Z) (10 * (sd.T / sd.e)) (w.w809109 * (sd.T + 1)) (sd.e * sd.T) ∧
      w225675 (s • w851296 w.W Z) ≤ sd.T := by
  have he := sd.w126749
  have hT : 100 ≤ sd.T := sd.w487912
  have w251178 : sd.e ≤ 1 / sd.T := sd.w174030
  have w462221 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at w251178; linarith
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hA := w883580.Field.v690086.w443747 w w512847 (N := sd.T) (e := sd.e * sd.T) (by linarith) (mul_pos he (by linarith)) w462221 hH
  have hR : 10 * sd.T ^ 2 / (sd.e * sd.T) = 10 * (sd.T / sd.e) := by
    have he0 : sd.e ≠ 0 := he.ne'
    have w404670 : sd.T ≠ 0 := by linarith
    field_simp
  rw [hR] at hA
  have w916902 : 0 ≤ w.w809109 := le_trans (Nat.cast_nonneg _) w.w284840
  have hsA := w883580.Field.v690086.w178017.v090508.smul w hA s
  have hF0 : (w851296 w.W Z).v463997 = 0 := (w.W.w292090 (w437213 w512847)).1
  have hn : w225675 (w851296 w.W Z) ≤ sd.T := by
    have h2 := w761826 (W := w.W) w512847
    have h0 := w603083 (w851296 w.W Z)
    nlinarith
  refine ⟨by rw [w560912.w064075, hF0, mul_zero], ?_, ?_⟩
  · refine w883580.Field.v690086.w178017.v090508.mono w hsA ?_ ?_ ?_
    · exact mul_le_of_le_one_left (by have := div_pos (by linarith : (0 : ℝ) < sd.T) he; linarith) hs'
    · exact mul_le_of_le_one_left (mul_nonneg w916902 (by linarith)) hs'
    · exact mul_le_of_le_one_left (mul_nonneg he.le (by linarith)) hs'
  · rw [w889675]
    calc (s : ℝ) * w225675 (w851296 w.W Z) ≤ 1 * sd.T := mul_le_mul hs' hn (w603083 _) (by norm_num)
      _ = sd.T := one_mul _

private theorem w048929 {e T N : ℝ} (he : 0 < e) (hT : 100 ≤ T) (w462221 : e * T ≤ 1) (w595136 : 0 ≤ N) :
    (4 * e + 2 * (e * T) + (5 * e + 4 * (e * T))) *
      (10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T))) ≤ e * T ^ 3 * (N + 1) := by
  have w939379 : 0 ≤ e * T := mul_nonneg he.le (by linarith)
  have hαγ : 4 * e + 2 * (e * T) + (5 * e + 4 * (e * T)) ≤ 7 * (e * T) := by
    have : 9 * e ≤ e * T := by nlinarith
    linarith
  have he1 : 100 * e ≤ 1 := by nlinarith
  have w665134 : N ≤ T * N := by nlinarith
  have w081100 : 0 ≤ T * N := mul_nonneg (by linarith) w595136
  have hM : 10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T)) ≤ 11 * T * (N + 1) := by
    have : 11 * T * (N + 1) = 11 * (T * N) + 11 * T := by ring
    rw [this]
    linarith
  have hq : 0 ≤ e * T ^ 2 * (N + 1) := mul_nonneg (mul_nonneg he.le (sq_nonneg _)) (by linarith)
  calc _ ≤ 7 * (e * T) * (11 * T * (N + 1)) := mul_le_mul hαγ hM (by linarith) (by linarith)
    _ = 77 * (e * T ^ 2 * (N + 1)) := by ring
    _ ≤ T * (e * T ^ 2 * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = e * T ^ 3 * (N + 1) := by ring

private theorem w078979 {X : Type} [PseudoMetricSpace X] (p₁ p₂ p₃ p₄ p₅ p₆ : X) :
    dist p₁ p₆ ≤ dist p₁ p₂ + dist p₂ p₃ + dist p₃ p₄ + dist p₄ p₅ + dist p₅ p₆ := by
  have h1 := dist_triangle4 p₁ p₂ p₃ p₄
  have h2 := dist_triangle4 p₁ p₄ p₅ p₆
  linarith

private theorem w683258 {sd : w816080} (hc : w.w809109 ≤ sd.T) (w660186 : w.w231743 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → w131897 → 𝓞 L} {V' : ν' → w131897 → 𝓞 L} {x x' : w.W.M.F} (hx : w.w937997 sd a V x)
    (hx' : w.w937997 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : w131897 → Δ} {Z' : w131897 → Δ'}
    (w512847 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (w837062 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) :
    ∃ P ∈ sd.ω.S,
      (∀ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sd.n), w.w356504 P sd.n sd.τ E V →
        dist (w.v040221 P x) (w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ≤ sd.e) ∧
      (∀ E' : ν' × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sd.n), w.w356504 P sd.n sd.τ E' V' →
        dist (w.v040221 P x') (w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ≤ sd.e) ∧
      dist (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) (w.v040221 P x ⊞₂ s • w.v040221 P (w851296 w.W Z)) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z')) (w.v040221 P x' ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (x ⊞₂ s • w851296 w.W Z) (x' ⊞₂ s' • w851296 w.W Z') ≤
        dist (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z')) + 5 * sd.e + 4 * (sd.e * sd.T) := by
  obtain ⟨-, hxA, w755455⟩ := hx
  obtain ⟨-, w788451, w412772⟩ := hx'
  obtain ⟨w029106, hfA, -⟩ := w741377 w sd w512847 hH hs
  obtain ⟨w260546, w619321, -⟩ := w741377 w sd hZ' w837062 hs'
  have he := sd.w126749
  have hT : 100 ≤ sd.T := sd.w487912
  have w743664 : sd.T ≤ sd.G := sd.w935568
  have w251178 : sd.e ≤ 1 / sd.T := sd.w174030
  have w462221 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at w251178; linarith
  have w916902 : 0 ≤ w.w809109 := le_trans (Nat.cast_nonneg _) w.w284840
  have hR1 : 1 ≤ 10 * (sd.T / sd.e) := by
    have : 1 ≤ sd.T / sd.e := by rw [le_div_iff₀ he]; nlinarith
    linarith
  have w897961 : 10 * (sd.T / sd.e) ≤ 10 * (sd.G / sd.e) := by
    have := (div_le_div_iff_of_pos_right he).2 w743664
    linarith
  have w207255 : 0 ≤ w.w809109 * (sd.T + 1) := mul_nonneg w916902 (by linarith)
  have hBf : w.w809109 * (sd.T + 1) ≤ 3000 * w.w809109 * sd.G := by
    nlinarith [mul_le_mul_of_nonneg_left (show sd.T + 1 ≤ 3000 * sd.G by linarith) w916902]
  have hB := w920300.v476373.w414532.w723599 w sd w660186 hc hxA w788451 w029106 w260546 hfA w619321 hR1 w897961 w207255 hBf
  obtain ⟨P, hP, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    v052466.w953472.exists sd.ω (v052466.w953472.v873474 sd.ω (v052466.w953472.v873474 sd.ω w755455 w412772) hB) (by norm_num)
  refine ⟨P, hP, h1, h2, ?_, ?_, h5⟩
  · rw [← w.w048352 P s (w851296 w.W Z)]
    exact h3
  · rw [← w.w048352 P s' (w851296 w.W Z')]
    exact h4

theorem w315057 {sd : w816080} (hc : w.w809109 ≤ sd.T) (w660186 : w.w231743 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → w131897 → 𝓞 L} {V' : ν' → w131897 → 𝓞 L} {x x' : w.W.M.F} (hx : w.w937997 sd a V x)
    (hx' : w.w937997 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : w131897 → Δ} {Z' : w131897 → Δ'}
    (w512847 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (w837062 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {η : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sd.n)), w.w356504 P sd.n sd.τ E V ∧
        w.w356504 P sd.n sd.τ E' V' ∧
        dist ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z))
          ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ≤ η) :
    dist (x ⊞₂ s • w851296 w.W Z) (x' ⊞₂ s' • w851296 w.W Z') ≤ η + sd.e * sd.T ^ 2 := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := w683258 hc w660186 hx hx' w512847 hZ' hH w837062 hs hs'
  obtain ⟨E, E', hE, w745764, hη⟩ := h P hP
  have w747348 : dist (w.v040221 P x ⊞₂ s • w.v040221 P (w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z)) ≤ sd.e := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h1 E hE
  have w583709 : dist (w.v040221 P x' ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ≤ sd.e := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2 E' w745764
  rw [dist_comm] at w583709 h4
  have t := w078979 (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) (w.v040221 P x ⊞₂ s • w.v040221 P (w851296 w.W Z))
    ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z'))
    (w.v040221 P x' ⊞₂ s' • w.v040221 P (w851296 w.W Z')) (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z'))
  have he := sd.w126749
  have hT : 100 ≤ sd.T := sd.w487912
  have hk : 13 * sd.e + 8 * (sd.e * sd.T) ≤ sd.e * sd.T ^ 2 := by
    have : 13 + 8 * sd.T ≤ sd.T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this he.le]
  have s1 := t.trans (add_le_add (add_le_add (add_le_add (add_le_add h3 w747348) hη) w583709) h4)
  linarith

theorem w167088 {sd : w816080} (hc : w.w809109 ≤ sd.T) (w660186 : w.w231743 sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → w131897 → 𝓞 L} {V' : ν' → w131897 → 𝓞 L} {x x' : w.W.M.F} (hx : w.w937997 sd a V x)
    (hx' : w.w937997 sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : w131897 → Δ} {Z' : w131897 → Δ'}
    (w512847 : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (w837062 : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {N : ℝ} (hN : w225675 x ≤ N) (hN' : w225675 x' ≤ N) {η₁ η₂ : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sd.n)), w.w356504 P sd.n sd.τ E V ∧
        w.w356504 P sd.n sd.τ E' V' ∧
        η₁ ≤ w530770 ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z))
          ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ∧
        w530770 ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z))
          ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ≤ η₂) :
    η₁ - sd.e * sd.T ^ 3 * (N + 1) ≤ w530770 (x ⊞₂ s • w851296 w.W Z) (x' ⊞₂ s' • w851296 w.W Z') ∧
      w530770 (x ⊞₂ s • w851296 w.W Z) (x' ⊞₂ s' • w851296 w.W Z') ≤ η₂ + sd.e * sd.T ^ 3 * (N + 1) := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := w683258 hc w660186 hx hx' w512847 hZ' hH w837062 hs hs'
  obtain ⟨E, E', hE, w745764, hη₁, hη₂⟩ := h P hP
  have hSp : P ∈ w.w467740 := w660186 hP
  have he := sd.w126749
  have hT : 100 ≤ sd.T := sd.w487912
  have w251178 : sd.e ≤ 1 / sd.T := sd.w174030
  have w462221 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at w251178; linarith
  have w595136 : 0 ≤ N := le_trans (w603083 x) hN
  have w939379 : 0 ≤ sd.e * sd.T := mul_nonneg he.le (by linarith)
  have w747348 : dist (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z)) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.v040221 P x ⊞₂ s • w.v040221 P (w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z)) ≤ sd.e := by
      refine (w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h1 E hE
    linarith [dist_triangle (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) (w.v040221 P x ⊞₂ s • w.v040221 P (w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z))]
  have w583709 : dist (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z')) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.v040221 P x' ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ≤ sd.e := by
      refine (w933315 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2 E' w745764
    linarith [dist_triangle (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z')) (w.v040221 P x' ⊞₂ s' • w.v040221 P (w851296 w.W Z')) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z'))]
  have hf := (w741377 w sd w512847 hH hs).2.2
  have hf' := (w741377 w sd hZ' w837062 hs').2.2
  have n1 : w225675 (x ⊞₂ s • w851296 w.W Z) ≤ N + sd.T := by
    have hd := w933315 x (s • w851296 w.W Z) 0 0
    rw [w360789] at hd
    exact hd.trans (add_le_add hN hf)
  have w570428 : w225675 (x' ⊞₂ s' • w851296 w.W Z') ≤ N + sd.T := by
    have hd := w933315 x' (s' • w851296 w.W Z') 0 0
    rw [w360789] at hd
    exact hd.trans (add_le_add hN' hf')
  have r1 := (w.w986725 hSp (x ⊞₂ s • w851296 w.W Z)).2
  have r2 := (w.w986725 hSp (x' ⊞₂ s' • w851296 w.W Z')).2
  have hab : |w225675 (x ⊞₂ s • w851296 w.W Z) - w225675 ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r1]
    exact (abs_dist_sub_le _ _ 0).trans w747348
  have hab' : |w225675 (x' ⊞₂ s' • w851296 w.W Z') - w225675 ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z'))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r2]
    exact (abs_dist_sub_le _ _ 0).trans w583709
  have w999239 : |dist (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z')) - dist ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z'))| ≤
      2 * (4 * sd.e + 2 * (sd.e * sd.T)) := by
    have w223204 := dist_dist_dist_le (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z')) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z'))
    rw [Real.dist_eq] at w223204
    exact w223204.trans ((add_le_add w747348 w583709).trans (le_of_eq (by ring)))
  have w378662 : dist (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z')) ≤
      w225675 (x ⊞₂ s • w851296 w.W Z) + w225675 (x' ⊞₂ s' • w851296 w.W Z') := by
    rw [← r1, ← r2]
    have := dist_triangle (w.v040221 P (x ⊞₂ s • w851296 w.W Z)) 0 (w.v040221 P (x' ⊞₂ s' • w851296 w.W Z'))
    rw [dist_comm (0 : (w.A.res P).M.F)] at this
    exact this
  have key := w024010 (α := 4 * sd.e + 2 * (sd.e * sd.T)) (γ := 5 * sd.e + 4 * (sd.e * sd.T))
    (w603083 _) (w603083 _) (w603083 _) (w603083 _) dist_nonneg dist_nonneg
    (by linarith) (by linarith) hab hab' (w.w412318 P _ _) (h5.trans (le_of_eq (by ring))) w999239 n1 w570428 w378662
  change |w530770 (x ⊞₂ s • w851296 w.W Z) (x' ⊞₂ s' • w851296 w.W Z') - w530770 ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a i) (E i)) ⊞₂ s • w.v040221 P (w851296 w.W Z)) ((w381257 Finset.univ fun i => w.v886128.v439092 P sd.n (a' i) (E' i)) ⊞₂ s' • w.v040221 P (w851296 w.W Z'))| ≤ _ at key
  have hK := w048929 he hT w462221 w595136
  obtain ⟨w456038, w475049⟩ := abs_le.mp (key.trans hK)
  constructor <;> linarith

end w920300.v476373
