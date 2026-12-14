module

public import P.M24752
public import P.M44901

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580

structure v232698 (c : ℕ) (B x : ℝ) (sc : w816080) (h : ℝ) : Prop where
  w487912 : x ^ c ≤ sc.T
  n_eq : sc.n = ⌈x⌉₊
  w174030 : sc.e ≤ (sc.T ^ c)⁻¹
  w669941 : h⁻¹ ≤ sc.τ
  w422166 : 100 * sc.T * h⁻¹ ≤ sc.τ
  w712866 : sc.T ^ c ≤ h
  w406919 : (h * sc.T) ^ c ≤ sc.lo
  w659948 : (h * sc.T) ^ c ≤ sc.ω.Λ
  w537392 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.v820467 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  w272391 : sc.Y ≤ 2 * sc.lo
  w771002 : Real.log sc.Y ≤ B * Real.log x
  w919198 : (h * sc.T) ^ c ≤ sc.G
  w445622 : sc.G ^ c ≤ sc.ω.Λ

structure w108486 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w883580.Field.v690086.w178017 L)
    (c : ℕ) (B x : ℝ) (sc : w816080) (h : ℝ) : Prop extends v232698 c B x sc h where
  w294370 : w.w183439 sc.ω ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  w490487 : w.w809109 ^ 10 ≤ Real.log x


structure w218267 (c : ℕ) (B x : ℝ) (sc : w816080) (h : ℝ) : Prop where
  w487912 : x ^ c ≤ sc.T
  w804391 : sc.n ≤ ⌈x⌉₊
  w174030 : sc.e ≤ (sc.T ^ c)⁻¹
  w669941 : h⁻¹ ≤ sc.τ
  w712866 : sc.T ^ c ≤ h
  w406919 : (h * sc.T) ^ c ≤ sc.lo
  w659948 : (h * sc.T) ^ c ≤ sc.ω.Λ
  w537392 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.v820467 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  w272391 : sc.Y ≤ 2 * sc.lo
  w771002 : Real.log sc.Y ≤ B * Real.log x
  w919198 : (h * sc.T) ^ c ≤ sc.G
  w445622 : sc.G ^ c ≤ sc.ω.Λ

theorem v232698.toD {c : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hs : v232698 c B x sc h) : w218267 c B x sc h :=
  ⟨hs.w487912, hs.n_eq.le, hs.w174030, hs.w669941, hs.w712866, hs.w406919, hs.w659948, hs.w537392, hs.thin, hs.w272391,
    hs.w771002, hs.w919198, hs.w445622⟩

theorem _root_.w883580.w816080.w689093 (sc : w816080) (m : ℕ) (hm : m ≤ sc.n) : m * Real.log sc.Y ≤ sc.T := by
  rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
  · calc (m : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY
      _ ≤ sc.T := sc.w746105
  · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hY.le
    linarith [sc.w487912]

def _root_.w883580.w816080.w436387 (sc : w816080) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) : w816080 :=
  { sc with n := m, w098468 := h1, w746105 := sc.w689093 m hm }

theorem _root_.w883580.w816080.w810513 (sc : w816080) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.e ≤ 1 / T₁ :=
  sc.w174030.trans (one_div_le_one_div_of_le (by linarith) h3)

theorem _root_.w883580.w816080.w195133 (sc : w816080) (T₁ : ℝ) (h2 : 100 ≤ T₁) (h3 : T₁ ≤ sc.T) :
    sc.τ ≤ (sc.e / T₁) ^ 4 := by
  have he := sc.w126749
  have w857782 : 0 < T₁ := by linarith
  have h : sc.e / sc.T ≤ sc.e / T₁ := div_le_div_of_nonneg_left he.le w857782 h3
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith [sc.w487912])
  exact sc.w840497.trans (pow_le_pow_left₀ h0 h 4)

def _root_.w883580.w816080.w488279 (sc : w816080) (T₁ : ℝ) (h1 : sc.n * Real.log sc.Y ≤ T₁) (h2 : 100 ≤ T₁)
    (h3 : T₁ ≤ sc.T) : w816080 where
  ω := sc.ω
  n := sc.n
  T := T₁
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := h1
  w487912 := h2
  w935568 := h3.trans sc.w935568
  w126749 := sc.w126749
  w174030 := w883580.w816080.w810513 sc T₁ h2 h3
  w282656 := sc.w282656
  w840497 := w883580.w816080.w195133 sc T₁ h2 h3
  w659948 := sc.w659948

end w920300
