module

public import P.M44585
import P.M68411
import P.M06609
import P.M72803

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
open w903466

theorem w541394 (x y : w560912 L) : x ⊞₂ y = v078602 x y := by
  have hx : dist (v563462 (1 / 2) (v078602 x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact w927665.w163662 x y
  have hy : dist (v563462 (1 / 2) (v078602 x y)) y = 1 / 2 * dist x y := by
    rw [v469900, dist_comm, dist_comm x y]; exact w927665.w163662 y x
  have h := v767560.w283495 x y (v563462 (1 / 2) (v078602 x y))
  rw [hx, hy] at h
  have hm : v767560.mid x y = v563462 (1 / 2) (v078602 x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := v563462 (1 / 2) (v078602 x y)) (y := v767560.mid x y)])).symm
  change (2 : ℝ≥0) • v767560.mid x y = v078602 x y
  rw [hm, v050755, ← w374550]
  norm_num [w955736]

theorem w823686 (x y : w560912 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [w541394, w358225]

theorem w360990 (x y : w560912 L) : w530770 x y = ∫ p, p.1 * p.2 ∂w663959 x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = w673397 x y
  rw [w927665.w656578, w927665.w656578, w927665.w561736]
  ring

theorem w773403 (x y : w560912 L) : (x ⊞₂ y).v008408 = (w663959 x y).map fun p => p.1 + p.2 := by
  rw [w541394]; exact w862918 x y

theorem w927244 (deg : L → ℝ) (h0 : deg ⊥ = 0)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : w560912 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    w615686 deg x + w615686 deg y ≤ w615686 deg (x ⊞₂ y) := by
  rw [w541394]
  exact w577358 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) (fun _ => trivial)

theorem w743507 (A : ℝ≥0) : LipschitzWith 1 (v311397 A : w560912 L → w560912 L) := w927665.w743507 A

theorem w387374 (A : ℝ≥0) (x : w560912 L) :
    dist x (x.v311397 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.v008408 :=
  w927665.w387374 A x

theorem w756577 {δ θ : ℝ} (hδ : 0 < δ) (x : w560912 L) : dist x (x.v189190 δ θ hδ) ≤ δ * √(v296260 L) :=
  w927665.w756577 hδ x

theorem w357627 (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : w560912 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    w615686 deg x + w615686 deg y ≤ w615686 deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [w541394]
  exact ⟨w577358 deg P h0 sup hx hy hx' hy', w621175 hx hx' hy'⟩

theorem w570544 {x x' y y' : w560912 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [w541394, w541394]
  intro c
  rw [w358225, w358225]
  exact iInf₂_mono fun c' _ => iSup_mono fun a => inf_le_inf (h a) (h' _)

theorem w693026 (x y : w560912 L) : w663959 x (x ⊞₂ y) = (w663959 x y).map fun p => (p.1, p.1 + p.2) := by
  rw [w541394]; exact w793837 x y

theorem w861523 (x y : w560912 L) (c : ℝ) : x.v933416 c ⊞₂ y = (x ⊞₂ y).v933416 c := by
  rw [w541394, w541394]
  refine w560912.ext (funext fun d => ?_)
  simp only [w328518, w358225]
  apply le_antisymm
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem w618397 (x : w560912 L) (c : ℝ) : x ⊞₂ const c = x.v933416 c := by
  have hc : (const c : w560912 L) = (const 0 : w560912 L).v933416 c :=
    w560912.ext (funext fun a => by simp only [w328518, w683294, sub_nonpos])
  rw [hc, w661912, w861523, ← v974325, w305512]

theorem v637671 (h : w143928 id) (x : w560912 L) : comp id h x = x := by
  refine w560912.ext (funext fun a => ?_)
  rw [w900059]
  exact le_antisymm (iSup₂_le fun b hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem w141597 (t : ℝ≥0) (h : w143928 fun a => t * a) (x : w560912 L) : t • x = comp _ h x := by
  refine w560912.ext (funext fun a => ?_)
  rw [v050755, w994537, w900059]
  split_ifs with ht
  · subst ht
    rw [w683294]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb => x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem w789865 (A : ℝ≥0) (h : w143928 fun a => max (-A) (min A a)) (x : w560912 L) :
    v311397 A x = comp _ h x := by
  refine w560912.ext (funext fun a => ?_)
  rw [w664324, w900059]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ max _ _ from le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ max _ _ from le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem w559687 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (x : w560912 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.v008408 :=
  w927665.w559687 φ ψ hφ hψ x

theorem w996392 {φ : ℝ → ℝ} (h : w143928 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : w560912 L → w560912 L) := w927665.w996392 h hK

theorem w805022 (x : w560912 L) : Tendsto (fun A : ℝ≥0 => v311397 A x) atTop (𝓝 x) :=
  w927665.w805022 x

theorem w363269 {x y : w560912 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.v933416 δ)
    (h₂ : y ≤ x.v933416 δ) :
    dist x y ≤ δ * √(v296260 L) := w927665.w363269 hδ h₁ h₂

theorem v826455 : IsClosed {p : w560912 L × w560912 L | p.1 ≤ p.2} := w927665.v826455

theorem w521216 {S : Set L} (hS : w919496.v510590 S ⊆ S) :
    IsClosed {x : w560912 L | ∀ a, x.step a ∈ S} :=
  w927665.w521216 hS

private theorem w246466 {φ ψ : ℝ → ℝ} (hφ : w143928 φ) (hψ : w143928 ψ) : w143928 (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.w127987
  obtain ⟨D, hD⟩ := hψ.w127987
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a => by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem w214418 {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem w766687 {φ k : ℝ → ℝ} (hφ : w143928 φ) (hk : w143928 k) : w143928 (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.w127987
  obtain ⟨D, hD⟩ := hk.w127987
  have w819175 := w214418 hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a => (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) w819175, mul_nonneg w819175 (abs_nonneg a)]

private theorem w745800 {e : ℝ} (he : 0 ≤ e) : w143928 fun t : ℝ => e * t :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h he, e, fun a => by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

private theorem w859228 {F : ℝ → ℝ} (hF : w143928 F) {e : ℝ} (he : 0 < e) :
    ∃ k : ℝ → ℝ, w143928 k ∧ ∀ t, k (F t + e * t) = t := by
  have hs : StrictMono fun t => F t + e * t :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s => {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have w974735 : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) => by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s => ⟨_, w974735 s⟩
  refine ⟨fun s => sSup (S s), ⟨fun s s' hss => csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht => le_trans (show F t + e * t ≤ s from ht) hss, (1 + |F 0|) / e, fun s => ?_⟩,
    fun t => ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (w974735 s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨w094685, w423175⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) w094685) h1, h2.trans (max_le hK w423175)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Set.Iic t from Set.ext fun _ => hs.le_iff_le, csSup_Iic]

private theorem w491027 {φ φ' : ℝ → ℝ} {h : w143928 φ} {h' : w143928 φ'} (e : φ = φ') (V : w560912 L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem w702566 {f g : ℝ → ℝ} (hf : w143928 f) (hg : w143928 g) (hgf : w143928 (g ∘ f)) (V : w560912 L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w900059]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
    exact (show a ≤ g (f c) from (show a ≤ g b from hb).trans (hg.mono (show b ≤ f c from hc)))
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (f c) (show a ≤ g (f c) from hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

private theorem w855707 (V z : w560912 L) {f : ℝ → ℝ} (hf : w143928 f) :
    Integrable (fun p : ℝ × ℝ => f p.1 * p.2) (w663959 V z) ∧
      w530770 (comp f hf V) z = ∫ p, f p.1 * p.2 ∂w663959 V z := by
  have hl : w663959 (comp f hf V) z = (w663959 V z).map fun p => (f p.1, p.2) := by
    conv_lhs => rw [← v637671 w927665.w434915 z]
    rw [w658064]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ => (f p.1, p.2)) (w663959 V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2)
      ((w663959 V z).map fun p => (f p.1, p.2)) := by fun_prop
  have hi := w927665.v154376 (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [w360990, hl, integral_map hm hg]

private theorem w105253 (V z : w560912 L) {φ ψ : ℝ → ℝ} (hφ : w143928 φ) (hψ : w143928 ψ)
    (h : w143928 (φ + ψ)) :
    w530770 (comp φ hφ V) z + w530770 (comp ψ hψ V) z = w530770 (comp (φ + ψ) h V) z := by
  obtain ⟨w674330, e1⟩ := w855707 V z hφ
  obtain ⟨w399631, e2⟩ := w855707 V z hψ
  rw [e1, e2, (w855707 V z h).2, ← integral_add w674330 w399631]
  congr 1; ext p; simp only [Pi.add_apply]; ring

theorem w595814 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (x : w560912 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw : w530770 a w + w530770 b w = w530770 w w := w105253 x w hφ hψ h
  have ha : w530770 a a + w530770 b a = w530770 w a := w105253 x a hφ hψ h
  have hb : w530770 a b + w530770 b b = w530770 w b := w105253 x b hφ hψ h
  have := w206583 a; have := w206583 b; have := w206583 w; have := w909958 a b
  have := w044525 a w; have := w044525 b w; have := w044525 b a
  have e : w225675 (a ⊞₂ b) ^ 2 = w225675 w ^ 2 := by linarith
  refine (w966426 ?_ ?_).symm
  · nlinarith [w603083 w, w603083 (a ⊞₂ b)]
  · linarith

private theorem w355399 (V x : w560912 L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂w663959 V x = ∫ p, G p.1 ∂w663959 V V := by
  have h0 : w143928 fun _ : ℝ => (0 : ℝ) := ⟨monotone_const, 0, fun a => by simp⟩
  have key : ∀ y : w560912 L, ∫ p, G p.1 ∂w663959 V y = ∫ p, G p.1 ∂w663959 V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := w560912.ext (funext fun a => by
      rw [w900059, w900059]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : w663959 V (comp _ h0 y) = (w663959 V y).map fun p => (p.1, 0) := by
      conv_lhs => rw [← v637671 w927665.w434915 V]
      rw [w658064]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem w094350 (W x : w560912 L) {g : ℝ → ℝ} (hg : w143928 g) :
    w530770 (comp g hg W) (W ⊞₂ x) = w530770 (comp g hg W) W + w530770 (comp g hg W) x := by
  have hgm : Measurable g := hg.mono.measurable
  obtain ⟨w674330, e1⟩ := w855707 W (W ⊞₂ x) hg
  obtain ⟨w399631, e2⟩ := w855707 W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (w663959 W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((w663959 W x).map fun p => (p.1, p.1 + p.2)) := by fun_prop
  rw [w693026] at w674330 e1
  rw [integral_map hm hf] at e1
  have w315631 := (integrable_map_measure hf hm).1 w674330
  have w514551 : Integrable (fun p : ℝ × ℝ => g p.1 * p.1) (w663959 W x) :=
    (w315631.sub w399631).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂w663959 W W = ∫ p, g p.1 * p.1 ∂w663959 W x := by
    have := w355399 W x (G := fun t => g t * t) (hgm.mul measurable_id)
    rw [this, w494806, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (w855707 W W hg).2, hW, ← integral_add w514551 w399631]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem w772878 (y z : w560912 L) : w530770 y (y ⊞₂ z) = w225675 y ^ 2 + w530770 y z := by
  have := v758105 y (y ⊞₂ z)
  rw [w809199, w909958] at this
  linarith

private theorem w288484 (W x : w560912 L) {g : ℝ → ℝ} (hg : w143928 g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have w759487 : w143928 (g + id) := w246466 hg w927665.w434915
  have w673740 := w595814 g id hg w927665.w434915 w759487 W
  rw [v637671] at w673740
  have w081924 : ∀ z, w530770 (comp g hg W ⊞₂ W) z = w530770 (comp g hg W) z + w530770 W z := fun z => by
    rw [w673740, ← w105253 W z hg w927665.w434915 w759487, v637671]
  set c := comp g hg W
  have hS : w530770 c (W ⊞₂ x) = w530770 c W + w530770 c x := w094350 W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : w225675 s ^ 2 =
      w225675 c ^ 2 + w225675 W ^ 2 + w225675 x ^ 2 + 2 * w530770 W x + 2 * w530770 c W + 2 * w530770 c x := by
    rw [w909958, w909958, hS]; ring
  have e2 : w225675 (c ⊞₂ W ⊞₂ x) ^ 2 =
      w225675 c ^ 2 + w225675 W ^ 2 + 2 * w530770 c W + w225675 x ^ 2 + 2 * (w530770 c x + w530770 W x) := by
    rw [w909958, w909958, ← w081924]
  refine w966426 ?_ ?_
  · nlinarith [w603083 s, w603083 (c ⊞₂ W ⊞₂ x)]
  · have a1 := w081924 s
    have a2 : w530770 c s = w225675 c ^ 2 + w530770 c (W ⊞₂ x) := w772878 c _
    have a3 := w828581 W c (W ⊞₂ x)
    have w560602 := w772878 W x
    have w531508 := w828581 x c (W ⊞₂ x)
    have w142267 : w530770 x (W ⊞₂ x) = w225675 x ^ 2 + w530770 x W := by rw [w661912]; exact w772878 x W
    have := w044525 s (c ⊞₂ W); have := w044525 s x; have := w044525 W c
    have := w044525 x c; have := w044525 x W
    rw [e2]
    linarith

private theorem w363911 {φ ψ : ℝ → ℝ} (hφ : w143928 φ) (hψ : w143928 ψ) (V x : w560912 L) (e : ℝ≥0)
    (he : e ∈ Set.Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have w681963 : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hl := w745800 w681963.le
  have hF : w143928 (ψ + fun t => (e : ℝ) * t) := w246466 hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [w141597 e hl V]; exact w595814 ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := w859228 hψ w681963
  have w157691 := w766687 hφ hk
  have w990265 : (φ ∘ k) ∘ (ψ + fun t => (e : ℝ) * t) = φ :=
    funext fun t => by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) w157691 (comp _ hF V) := by
    rw [w702566 hF w157691 (w766687 w157691 hF)]; exact w491027 w990265.symm V
  rw [hbe, ha]
  exact w288484 _ x w157691

theorem w566749 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (V x : w560912 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← w595814 φ ψ hφ hψ h V]
  have key := w363911 hφ hψ V x
  have w246440 : ∀ {f g : ℝ≥0 → w560912 L}, Continuous f → Continuous g → Continuous fun e => f e ⊞₂ g e :=
    fun hf hg => w327532.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 => e • V :=
    w903466.v984805.comp₂ continuous_id continuous_const
  have w851697 := w246440 (f := fun _ => comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((w246440 continuous_const (w246440 w851697 continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((w246440 (w246440 continuous_const w851697) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he => (key e he).symm))
  rwa [w903466.v720974, w360789] at this

end w560912

end w357961
