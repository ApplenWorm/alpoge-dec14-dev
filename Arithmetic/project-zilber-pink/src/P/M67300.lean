module
public import P.M04298
public import P.M94598
public import P.M91076
public import P.M73033
public import P.M93284
public import P.M11425

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492
open w883580.Cone.w954366

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w084121 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ} (hlo : 0 < lo)
    (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} (w573381 : v ∉ N) {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (w877478 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (w592256 : ∀ μ ∈ U, t ≤ r μ) :
    m * w025060 p (w883580.v036057 p r) (w868153 U) + t * w254600 p (w868153 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w255659 S n (w398937 n r) L) (w045069 S n N U m E₁ E₂) := by
  exact w758739 S hW hU hUI hlo w930454 hm hk hE w573381 hF hr w877478 ht w592256

theorem w617434 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ} (hlo : 0 < lo)
    (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} (w573381 : v ∉ N) {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    v376252 p n a (w398937 m (w868153 U)) + v376252 p n c (w398937 (m + 1) (w868153 U)) +
        θ * w025060 p (w868153 U) (w868153 U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (w255659 S n a L ⊞₂ w255659 S n c L') (w045069 S n N U m E₁ E₂) := by
  classical
  set ξ := w045069 S n N U m E₁ E₂ with w705032
  set κ := w025060 p (w868153 U) (w868153 U) with w493070
  set Φ := fun w => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w with w149044
  set u := w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with w657862
  set w433116 := w255659 S n (fun i μ => a i μ - θ * w398937 (m + 1) (w868153 U) i μ) L ⊞₂
    w255659 S n (fun i μ => c i μ - θ * w398937 m (w868153 U) i μ) L' with w858751
  set G := v376252 p n a (w398937 m (w868153 U)) + v376252 p n c (w398937 (m + 1) (w868153 U)) with w281082
  have w128625 : 0 < N.card := by omega
  have w595136 : (0 : ℝ) < N.card := by exact_mod_cast w128625
  have hε0 : (0 : ℝ) < (N.card : ℝ)⁻¹ := inv_pos.mpr w595136
  have w316566 : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have w336326 : 0 ≤ κ := by
    rw [w493070]
    exact integral_nonneg fun μ => by positivity
  have hsplit := w876814 S hW hU hUI hm hk hE hF ha hc hac hθ w236188
  have w046396 := w628217.w935685 (ξ := ξ) (s := v343061 (K := w702044 p) p v) (z := θ • Φ v) (z' := w433116)
  have hlip := w628217.w887848 (ξ := ξ) (s := v343061 (K := w702044 p) p v) (z := θ • u) (z' := θ • Φ v)
  have w423081 := w807864 S hW hU hUI hm hk hE w573381 θ hθ
  have hgen := w478053 S hW hU hUI hm hk hE w433116
  have w254702 := w786636 S hW hU hUI hm hk hE
  have w209454 := w001503 S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left w209454 θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, w530770 w433116 (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => w530770 w433116 (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw => w197030 S hW hU hUI hm hk hE hF ha hc hac hθ w236188 (fun h => w573381 (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have w728969 : G - 2 * θ * m * κ ≤ w530770 (w628217.w220534 _ w433116) ξ := by
    have : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * (G - 2 * θ * m * κ)) ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, w530770 w433116 (Φ w) :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ w595136.ne', one_mul] at this
    exact this.trans hgen
  set r := w225675 ξ with w350856
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with w039754
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt w336326
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with w262948
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [w254702, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX w336326
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have w137697 : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [w254702]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg w965683 (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [w046396, hlip, w423081, w728969, w137697, hdr]

end w883580.Cone
