module

public import P.M81139
import P.M74262
import P.M49649
import P.M71103
import P.M81603
import P.M06609
import P.M99878
import P.M10674

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466
open scoped NNReal

theorem w872407 (t : ℝ≥0) (s : ℝ) : w560912.w143928 fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem w423989 (t : ℝ≥0) : w560912.w143928 fun a : ℝ => (t : ℝ) * a := by
  simpa using w872407 t 0

theorem w966874 {L : Type*} [w694147 L] (t : ℝ≥0) (s : ℝ) (x : w560912 L) :
    w560912.comp (fun a => (t : ℝ) * a + s) (w872407 t s) x = (t • x).v933416 s := by
  rw [w560912.w141597 t (w423989 t) x]
  apply w560912.ext
  funext a
  rw [w560912.w900059, w560912.w328518, w560912.w900059]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem w284132 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + w225675 V ^ 2 - 2 * (w530770 W V - w530770 O V) := by
  have h1 := w903466.w828581 W O V
  have h2 := w903466.w909958 O V
  have e1 : w530770 W (O ⊞₂ V) = (w225675 W ^ 2 + w225675 (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : w530770 W O = (w225675 W ^ 2 + w225675 O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

theorem w428284 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b) (t : ℝ≥0)
    (ht : (t : ℝ) = κ⁻¹) (q : ℕ) :
    dist ((t • c.w324956 g hg q).v933416 (w669257 : ℝ)) (w596062 c g hg hκ b w669257 θ q) ≤ b * √(q : ℝ) := by
  rw [← w966874 t (w669257 : ℝ) (c.w324956 g hg q)]
  unfold w596062
  have hd := w560912.w559687 (fun a => (t : ℝ) * a + w669257) (w763058 κ b w669257 θ) (w872407 t w669257)
    (w337972 hκ b w669257 θ) (c.w324956 g hg q)
  have w743982 : (0 : ℝ) < b := by exact_mod_cast hb
  have key := w560912.w927665.w037161 (μ := (c.w324956 g hg q).v008408)
    (f := fun a => (t : ℝ) * a + w669257 - w763058 κ b w669257 θ a) w743982.le hd
    (MeasureTheory.ae_of_all _ fun a => ?_)
  · rw [w560912.w501527, w322504.w414012, Fintype.card_fin, hM, mul_one] at key
    exact key
  · simp only [w763058]
    set y : ℝ := a / κ + w669257 + θ with hy
    have h1 := Int.floor_le (y / b)
    have h2 := Int.lt_floor_add_one (y / b)
    have e : (b : ℝ) * (y / b) = y := by field_simp
    have w860464 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 w743982.le
      linarith
    have h2' : y - b < (b : ℝ) * ⌊y / b⌋ := by
      have := mul_lt_mul_of_pos_left h2 w743982
      rw [mul_add, e, mul_one] at this
      linarith
    have w986238 : (t : ℝ) * a = a / κ := by rw [ht]; ring
    rw [w986238, abs_le]
    constructor <;> linarith

theorem v591684 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    (htop : ∀ x ≤ -κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊤)
    (hbot : ∀ x > κ * ((w669257 : ℝ) - b), c.step x = w657597.const ⊥) {z : M.F} (hz : w327685 z w669257) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (w459726 (z.v933416 w669257) q) (v387518 c g hg hκ b w669257 θ q) ≤
        √(q : ℝ) * (dist z a' + √(w225675 a' ^ 2 + c.w545985 c / κ ^ 2 - 2 * c.v748064 g a' / κ) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have w592256 : (t : ℝ) = κ⁻¹ := rfl
  set T : ℝ := w225675 a' ^ 2 + c.w545985 c / κ ^ 2 - 2 * c.v748064 g a' / κ with hT
  set F : ℕ → ℝ := fun q => w225675 a' ^ 2 + (t : ℝ) ^ 2 * c.w545985 c -
    2 * (t : ℝ) * ((w530770 (w459726 a' q) (c.w324956 g hg q) - w530770 (w459726 (0 : M.F) q) (c.w324956 g hg q)) / q) with hF
  have w601808 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (w225675 a' ^ 2 + (t : ℝ) ^ 2 * c.w545985 c) - 2 * (t : ℝ) * c.v748064 g a' := by
      rw [hT, w592256]; ring
    rw [e1]
    refine (((w569116.w596960 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp w601808).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : w225675 a' = dist a' 0 := rfl
  have d1 : dist (w459726 (z.v933416 w669257) q) (w459726 (a'.v933416 w669257) q) = √(q : ℝ) * dist z a' := by
    rw [w738349, w560912.w600814]
  have d2 : dist (w459726 (a'.v933416 w669257) q) (w459726 (0 : M.F) q ⊞₂ (t • c.w324956 g hg q).v933416 (w669257 : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [w357961.w904492.w717263, w903466.w661912 (w459726 (0 : M.F) q), w560912.w861523, w560912.w600814,
      w903466.w661912]
    have hsq := w284132 (w459726 a' q) (w459726 (0 : M.F) q) (t • c.w324956 g hg q)
    rw [w070130 a' 0 q, w903466.w889675, w903466.w659468, w903466.w659468, mul_pow,
      w569116.w303705 hg c q] at hsq
    have w674725 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.w545985 c) -
        2 * ((t : ℝ) * w530770 (w459726 a' q) (c.w324956 g hg q) - t * w530770 (w459726 (0 : M.F) q) (c.w324956 g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul w190203.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [w674725]; exact hsq)
  have d3 : dist (w459726 (0 : M.F) q ⊞₂ (t • c.w324956 g hg q).v933416 (w669257 : ℝ)) (v387518 c g hg hκ b w669257 θ q) ≤
      b * √(q : ℝ) := by
    unfold v387518
    calc _ ≤ dist (w459726 (0 : M.F) q) (w459726 (0 : M.F) q) +
          dist ((t • c.w324956 g hg q).v933416 (w669257 : ℝ)) (w596062 c g hg hκ b w669257 θ q) := w903466.w933315 _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact w428284 hM c hg hκ hb hθ w511358 t w592256 q
  have w881442 := dist_triangle4 (w459726 (z.v933416 w669257) q) (w459726 (a'.v933416 w669257) q)
    (w459726 (0 : M.F) q ⊞₂ (t • c.w324956 g hg q).v933416 (w669257 : ℝ)) (v387518 c g hg hκ b w669257 θ q)
  have e : √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T))
  rw [e]
  linarith

end w920300.w403676.v774328
