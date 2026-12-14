module

public import P.M91504
public import P.M99949
public import P.M16512
public import P.M12783
public import P.M40757
public import P.M88534
public import P.M47611
public import P.M10689

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

namespace w184827

theorem w284571 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {x₁ x₂ y₁ y₂ Φ R : X}
    {g Z T M K : ℝ} (w512847 : 100 ≤ Z) (hK : 1 ≤ K) (hM : 1 ≤ M) (w857782 : (K ^ 2 * Z ^ 4) ^ 2 ≤ T)
    (w944431 : K ^ 2 * Z ^ 4 * M * Z ^ 2 ≤ T) (hg : g ≤ Z ^ 3) (hn₁ : w225675 y₁ ^ 2 ≤ g + T⁻¹)
    (hn₂ : w225675 y₂ ^ 2 ≤ g + T⁻¹) (hΦ : dist Φ R ≤ √g + (K ^ 2 * Z ^ 4)⁻¹)
    (hi₁ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ w530770 Φ x₁) (hi₂ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ w530770 Φ x₂)
    (hd₁ : dist x₁ y₁ ≤ (T ^ 2)⁻¹) (hd₂ : dist x₂ y₂ ≤ (T ^ 2)⁻¹) (hR : w225675 R ≤ M * (Z * T))
    (hS : w530770 R (y₁ ⊞₂ y₂) ≤ w225675 (y₁ ⊞₂ y₂) * (K ^ 2 * Z ^ 4)⁻¹) : dist y₁ y₂ ≤ K⁻¹ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hW] at w857782 w944431 hΦ hi₁ hi₂ hS
  have w081952 : 1 ≤ Z := by linarith
  have w019326 : 100 ≤ Z ^ 4 := w512847.trans (le_self_pow₀ w081952 (by norm_num))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have w226192 : 100 ≤ W := by
    rw [hW]
    have := mul_le_mul hK2 w019326 (by norm_num) (by linarith)
    linarith
  have w546108 : 0 < W := by linarith
  have w735590 : 0 < T := lt_of_lt_of_le (pow_pos w546108 2) w857782
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = W⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hΦ hi₁ hi₂ hS
  rw [← ht] at hn₁ hn₂
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 w546108
  have w503105 : w ≤ 1 / 100 := by
    rw [hw, one_div]
    exact inv_anti₀ (by norm_num) w226192
  have w846707 : 0 < t := by rw [ht]; exact inv_pos.2 w735590
  have w895881 : t ≤ w ^ 2 := by
    rw [ht, hw, inv_pow]
    exact inv_anti₀ (pow_pos w546108 2) w857782
  have hww : w ^ 2 ≤ w / 100 := by
    have := mul_le_mul_of_nonneg_left w503105 hw0.le
    rw [sq]
    linarith
  have w870312 : M * Z ^ 2 * t ≤ w := by
    rw [ht, hw, ← div_eq_mul_inv, div_le_iff₀ w735590, ← div_eq_inv_mul, le_div_iff₀ w546108]
    linarith
  have w421401 : T * t = 1 := by rw [ht]; exact mul_inv_cancel₀ w735590.ne'
  have w469865 : (T ^ 2)⁻¹ = t ^ 2 := by rw [ht, inv_pow]
  rw [w469865] at hd₁ hd₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √g := ⟨_, rfl⟩
  rw [← hs] at hΦ
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have w862527 : s ≤ Z ^ 2 := by
    have w341115 : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ w081952 (by norm_num)
    calc s = √g := hs
      _ ≤ √((Z ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (Z ^ 2) ^ 2 = Z ^ 4 by ring])
      _ = Z ^ 2 := Real.sqrt_sq (by positivity)
  have hgs : g ≤ s ^ 2 ∧ s ^ 2 ≤ g + t := by
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [hs, Real.sq_sqrt hg0]
      exact ⟨le_rfl, by linarith⟩
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hg0.le]
      have := sq_nonneg (w225675 y₁)
      constructor <;> norm_num <;> linarith
  have hy : ∀ y : X, w225675 y ^ 2 ≤ g + t → w225675 y ≤ s + w := by
    intro y hy
    by_contra h
    push_neg at h
    have h1 := mul_self_lt_mul_self (add_nonneg hs0 hw0.le) h
    have h2 : (s + w) * (s + w) = s ^ 2 + w ^ 2 + 2 * (s * w) := by ring
    have h3 : w225675 y * w225675 y = w225675 y ^ 2 := by ring
    have h4 := mul_nonneg hs0 hw0.le
    linarith [hgs.1]
  have hq : ∀ x y : X, w530770 Φ x - (dist Φ R + w225675 R) * dist x y ≤ w530770 Φ y := by
    intro x y
    have q := w097848 Φ R x y
    have a := w366186 R x y
    have e : (dist Φ R + w225675 R) * dist x y = dist Φ R * dist x y + w225675 R * dist x y := by ring
    linarith [le_abs_self (w530770 R x - w530770 R y)]
  have w032394 : ∀ x y : X, dist x y ≤ t ^ 2 → (dist Φ R + w225675 R) * dist x y ≤ 2 * w := by
    intro x y hxy
    have h0 := dist_nonneg (x := x) (y := y)
    have w221876 := w603083 R
    have hb : 0 ≤ Z ^ 2 + 1 + M * (Z * T) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg (by linarith) w735590.le))
    have h1 : (dist Φ R + w225675 R) * dist x y ≤ (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 :=
      mul_le_mul (by linarith) hxy h0 hb
    have h2 : (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 = (Z ^ 2 + 1) * t * t + M * Z * (T * t) * t := by ring
    rw [w421401, mul_one] at h2
    have h5 : Z ^ 2 * t ≤ M * Z ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (sq_nonneg Z) w846707.le)
      linarith
    have w911673 : (Z ^ 2 + 1) * t = Z ^ 2 * t + t := by ring
    have h3 : (Z ^ 2 + 1) * t ≤ 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h3 w846707.le
    have hp : 0 ≤ M * Z * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) w846707.le
    have w376869 := mul_le_mul_of_nonneg_left w512847 hp
    have w004267 : M * Z * t * Z = M * Z ^ 2 * t := by ring
    linarith
  have hy₁ := hy y₁ hn₁
  have hy₂ := hy y₂ hn₂
  have w749195 := hq x₁ y₁
  have w865522 := hq x₂ y₂
  have he₁ := w032394 x₁ y₁ hd₁
  have he₂ := w032394 x₂ y₂ hd₂
  have w055743 := w603083 (y₁ ⊞₂ y₂)
  have hS' := mul_le_mul_of_nonneg_left (show w ≤ 4 * w by linarith) w055743
  have key := w692930 (x₁ := y₁) (x₂ := y₂) (Φ := Φ) (R := R) (s := s) (ε := 4 * w) hs0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hgs.2]) (by linarith [hgs.2])
    (by linarith)
  have hfin : 8 * (4 * w) * (3 * s + 2 * (4 * w) + 1) ≤ (K⁻¹) ^ 2 := by
    have hZ2 : 10000 ≤ Z ^ 2 := by
      have := mul_le_mul w512847 w512847 (by norm_num) (by linarith)
      rw [sq]
      linarith
    have hA : 3 * s + 2 * (4 * w) + 1 ≤ 4 * Z ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 8 * (4 * w))
    have hz : 128 * Z ^ 2 * (Z ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) 4)]
      have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ Z ^ 2 by linarith) (sq_nonneg Z)
      linarith [show Z ^ 4 = Z ^ 2 * Z ^ 2 by ring]
    have h2 : 128 * Z ^ 2 * w ≤ (K⁻¹) ^ 2 := by
      rw [hw, hW, inv_pow]
      calc 128 * Z ^ 2 * (K ^ 2 * Z ^ 4)⁻¹ = (K ^ 2)⁻¹ * (128 * Z ^ 2 * (Z ^ 4)⁻¹) := by
            rw [mul_inv]; ring
        _ ≤ (K ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (K ^ 2)⁻¹ := mul_one _
    have e : 8 * (4 * w) * (4 * Z ^ 2) = 128 * Z ^ 2 * w := by ring
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 (by linarith)) two_ne_zero).1 (key.trans hfin)

end w184827

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w400053 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L) {ν : Type} [Fintype ν] [DecidableEq ν] (b : ν → w354910 L) (q : ν → ℕ)
      [∀ i, NeZero (q i)] (w220291 : ∀ i, w131897 → w778835 E.w.D (q i)) (Ê : w131897 → w778835 E.w.D (E.P ^ r))
      (H₁ H₂ : w131897 → w778835 E.w.D (E.w430760 r)) (A₁ A₂ : w131897 → w778835 E.w.D E.top) (Φ : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m (b i) (q i)) →
      w369767 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun i => w220291 i ω)) → w369767 A₁ → w369767 A₂ →
      v780494 (fun ω => E.w.w623945 1 A₁ ω ≠ E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H₁ ω) ≤ E.sc.τ / 4 →
      v780494 (fun ω => E.w.w623945 1 A₂ ω ≠ E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H₂ ω) ≤ E.sc.τ / 4 →
      dist Φ (E.S.v040221 (E.w158919 b q w220291)) ≤ Real.sqrt (w979548 m a a) + (E.Z ^ k')⁻¹ →
      w979548 m a a - (E.Z ^ k')⁻¹ ≤ w530770 Φ (E.v153280 a E.top A₁) →
      w979548 m a a - (E.Z ^ k')⁻¹ ≤ w530770 Φ (E.v153280 a E.top A₂) →
      E.w267190 m r (E.Z ^ k)⁻¹ a := by
  intro κ k
  obtain ⟨c₁, hS⟩ := w184827.w046455 (L := L) κ (2 * k + 4)
  obtain ⟨c₂, hN⟩ := w184827.w798295 (L := L)
  obtain ⟨c₃, w679712⟩ := w184827.w621385 (L := L)
  obtain ⟨c₄, hG⟩ := w184827.w850578 (L := L)
  obtain ⟨w319233, hF⟩ := w184827.w988617 (L := L)
  obtain ⟨c₆, hA⟩ := w184827.w852044 (L := L)
  obtain ⟨w114470, w528665⟩ := w184827.w697565 (L := L)
  obtain ⟨w509120, hUp⟩ := w184827.w903756 (L := L)
  obtain ⟨w268302, w721042⟩ := w184827.w464910 (L := L)
  obtain ⟨w058188, w644548⟩ := w184827.w005887 (L := L)
  obtain ⟨w097368, hT⟩ := w184827.w115609 (L := L)
  refine ⟨2 * k + 4, c₁ + c₂ + c₃ + c₄ + w319233 + c₆ + w114470 + w509120 + w268302 + w058188 + w097368 + (4 * k + κ + 20), ?_⟩
  intro E hE m r a ν _ _ b q _ w220291 Ê H₁ H₂ A₁ A₂ Φ hν hm1 w677183 hmn ha hr hb hU hA₁ hA₂ hp₁ hp₂ hΦ hi₁ hi₂
  have ok : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + w319233 + c₆ + w114470 + w509120 + w268302 + w058188 + w097368 + (4 * k + κ + 20) →
      E.v364617 c' := fun c' h => w541013.v364617.mono h hE
  obtain ⟨hU', w015004, w294491, w677797, hUX⟩ := w184827.w278959 hU
  have w604799 : E.w323743 m a E.top := hF E (ok _ (by omega)) m a hm1 hmn w677183 ha
  have hu₁ := w721042 E (ok _ (by omega)) r Ê H₁ hr w294491
  have hu₂ := w721042 E (ok _ (by omega)) r Ê H₂ hr w677797
  have w605465 := hA E (ok _ (by omega)) m r a Ê H₁ A₁ w604799 hr w294491 hA₁ hp₁
  have w776315 := hA E (ok _ (by omega)) m r a Ê H₂ A₂ w604799 hr w677797 hA₂ hp₂
  have hn₁ := hN E (ok _ (by omega)) m E.top a (E.w302592 r Ê H₁ E.top) w604799 hu₁
  have hn₂ := hN E (ok _ (by omega)) m E.top a (E.w302592 r Ê H₂ E.top) w604799 hu₂
  have hfix := w644548 E (ok _ (by omega)) m r a Ê H₁ H₂ w604799 hr w015004
  have w237077 := hS E (ok _ (by omega)) m b q w220291 (fun ω => (Ê ω, H₁ ω, H₂ ω)) _ hν hb hU' hfix
  have hnR := w679712 E (ok _ (by omega)) m b q w220291 hb hUX
  have w156420 := hG E (ok _ (by omega)) m a ha w677183
  have w512847 : 100 ≤ E.Z := E.w472339
  have w081952 : 1 ≤ E.Z := by linarith
  have w665134 : E.Z ^ (4 * k + κ + 20) ≤ E.sc.T := (ok _ (by omega)).2.1
  have w284395 : (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) := by ring
  have w857782 : ((E.Z ^ k) ^ 2 * E.Z ^ 4) ^ 2 ≤ E.sc.T := by
    rw [w284395, ← pow_mul]
    exact (pow_le_pow_right₀ w081952 (by omega)).trans w665134
  have w944431 : (E.Z ^ k) ^ 2 * E.Z ^ 4 * E.Z ^ κ * E.Z ^ 2 ≤ E.sc.T := by
    rw [w284395, ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ w081952 (by omega)).trans w665134
  have hR : w225675 (E.S.v040221 (E.w158919 b q w220291)) ≤ E.Z ^ κ * (E.Z * E.sc.T) :=
    hnR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg (by linarith) (le_trans (pow_nonneg (by linarith) _) w665134)))
  rw [← w284395] at hΦ hi₁ hi₂ w237077
  have w337904 := w184827.w284571 w512847 (one_le_pow₀ w081952) (one_le_pow₀ w081952) w857782 w944431 w156420 hn₁ hn₂
    hΦ hi₁ hi₂ w605465 w776315 hR w237077
  have w286148 := hUp E (ok _ (by omega)) r Ê H₁ H₂ hr w015004
  refine hT E (ok _ (by omega)) m r _ a w604799 (E.w302592 r Ê H₁ E.top) H₂ w286148 ?_
  rw [w528665 E (ok _ (by omega)) r Ê H₁ H₂ hr]
  exact w337904

end w920300.w541013

end
