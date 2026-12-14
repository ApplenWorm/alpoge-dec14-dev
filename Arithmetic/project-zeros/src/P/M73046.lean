module

public import P.M06294
public import P.M53358
import P.M74262
import P.M49649
import P.M16932
import P.M64423
import P.M71103
import P.M81603
import P.M06609
import P.M99878
import P.M80258
import P.M60512
import P.M10674
import P.M96269

@[expose] public section

noncomputable section

namespace w920300.w403676.w062624

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 MeasureTheory
open scoped NNReal

namespace w332073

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

theorem w193805 (t : ℝ≥0) (s L : ℝ) (hL : 0 ≤ L) :
    w560912.w143928 fun a : ℝ => min (max ((t : ℝ) * a + s) 0) L := by
  refine ⟨fun x y hxy => ?_, ⟨L, fun a => ?_⟩⟩
  · have : (t : ℝ) * x + s ≤ t * y + s := by
      have h : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
      linarith
    exact min_le_min_right _ (max_le_max_right _ this)
  · have h0 : 0 ≤ min (max ((t : ℝ) * a + s) 0) L := le_min (le_max_right _ _) hL
    have h1 : min (max ((t : ℝ) * a + s) 0) L ≤ L := min_le_right _ _
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg hL (abs_nonneg a)]

theorem w253040 {u v L : ℝ} (w961853 : 0 ≤ v) (w263956 : v ≤ L) :
    (u - min (max u 0) L) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left (w961853.trans w263956), sub_zero]
    nlinarith [mul_nonneg w961853 (by linarith : (0 : ℝ) ≤ v - 2 * u)]
  · rw [max_eq_left hu]
    rcases le_total u L with w625572 | w625572
    · rw [min_eq_left w625572, sub_self]
      nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_right w625572]
      nlinarith [mul_nonneg (sub_nonneg.2 w263956) (by linarith : (0 : ℝ) ≤ 2 * u - v - L)]

theorem w055924 {y θ L : ℝ} {b : ℕ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (w511358 : θ < b) :
    |min (max y 0) L - b * ⌊min (max (y + θ) 0) L / b⌋| ≤ b := by
  have w743982 : (0 : ℝ) < b := by exact_mod_cast hb
  have hvu : min (max (y + θ) 0) L ≤ min (max y 0) L + θ := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have huv : min (max y 0) L ≤ min (max (y + θ) 0) L :=
    min_le_min_right _ (max_le_max_right _ (by linarith))
  set v := min (max (y + θ) 0) L with w573381
  have h1 := Int.floor_le (v / b)
  have h2 := Int.lt_floor_add_one (v / b)
  have e : (b : ℝ) * (v / b) = v := by field_simp
  have w860464 : (b : ℝ) * ⌊v / b⌋ ≤ v := by
    have := mul_le_mul_of_nonneg_left h1 w743982.le
    linarith
  have h2' : v - b < (b : ℝ) * ⌊v / b⌋ := by
    have := mul_lt_mul_of_pos_left h2 w743982
    rw [mul_add, e, mul_one] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

end w332073

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}

theorem w255670 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) : w110438 g ≠ 0 := by
  intro h
  simp only [w110438, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
  apply hg
  rw [Matrix.det_fin_two, h.1, h.2]
  ring

theorem w358185 (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0) (q : ℕ) :
    (c.w324956 g hg q).v008408 = (q : ℝ≥0) • (c.v892529 p).v008408 := by
  refine w560912.w556583 _ fun a => ?_
  have e : ((q : ℝ≥0) • (c.v892529 p).v008408).real (Set.Ici a) = (q : ℝ) * (c.v892529 p).v008408.real (Set.Ici a) := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [e, w560912.w212221, w322504.w230914, w322504.w230914]
  change (q : ℝ) * w322504.w553964 ((c.step a).v892529 p) = w322504.w553964 ((c.step a).w324956 g q)
  rw [w657597.w453610 _ hp, w657597.w476950 (hg := hg)]

theorem v591684 (hM : M.v296260 = 1) (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b w669257 : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257) {θ : ℝ} (hθ : 0 ≤ θ) (w511358 : θ < b)
    {z : M.F} (hz : w327685 z w669257) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (w459726 (z.v933416 w669257) q) (w043825 c g hg hκ b w669257 θ q) ≤
        √(q : ℝ) * (2 * (dist z a' + √(w225675 a' ^ 2 + c.w545985 c / κ ^ 2 - 2 * c.v748064 g a' / κ)) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have w592256 : (t : ℝ) = κ⁻¹ := rfl
  have w743982 : (0 : ℝ) < b := by exact_mod_cast hb
  set T : ℝ := w225675 a' ^ 2 + c.w545985 c / κ ^ 2 - 2 * c.v748064 g a' / κ with hT
  set F : ℕ → ℝ := fun q => w225675 a' ^ 2 + (t : ℝ) ^ 2 * c.w545985 c -
    2 * (t : ℝ) * ((w530770 (w459726 a' q) (c.w324956 g hg q) - w530770 (w459726 (0 : M.F) q) (c.w324956 g hg q)) / q) with hF
  have w601808 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (w225675 a' ^ 2 + (t : ℝ) ^ 2 * c.w545985 c) - 2 * (t : ℝ) * c.v748064 g a' := by
      rw [hT, w592256]; ring
    rw [e1]
    refine (((w569116.w596960 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  have hp := w255670 hg
  set f : M.F := c.v892529 (w110438 g) with hf
  have w741467 : dist (t • f) a' ≤ √T := by
    have w477050 : c.w545985 c = w225675 f ^ 2 := w569116.w439138 c hp
    have hcon : c.v748064 g a' ≤ w530770 a' f := w569116.w863831 hg c a'
    have e1 : w530770 a' (t • f) = (w225675 a' ^ 2 + w225675 (t • f) ^ 2 - dist a' (t • f) ^ 2) / 2 := rfl
    rw [w903466.w659468, w903466.w889675, w592256] at e1
    have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
    have h3 : κ⁻¹ * c.v748064 g a' ≤ κ⁻¹ * w530770 a' f := mul_le_mul_of_nonneg_left hcon hk
    have e2 : c.w545985 c / κ ^ 2 = (κ⁻¹ * w225675 f) ^ 2 := by rw [w477050]; field_simp
    have w694113 : 2 * c.v748064 g a' / κ = 2 * (κ⁻¹ * c.v748064 g a') := by field_simp
    have hsq : dist (t • f) a' ^ 2 ≤ T := by
      rw [dist_comm, hT, e2, w694113]
      nlinarith
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (t • f) a')]
    exact Real.sqrt_le_sqrt hsq
  have hzf : dist (t • f) z ≤ dist z a' + √T := by
    have := dist_triangle (t • f) a' z
    rw [dist_comm a' z] at this
    linarith
  have hzr : ∀ᵐ p ∂(w560912.w663959 f z), p.2 ∈ Set.Icc (-(w669257 : ℝ)) w669257 := by
    have h1 : z.step (-(w669257 : ℝ)) = ⊤ := hz.2.1
    have h2 : ∀ a > (w669257 : ℝ), z.step a = ⊥ := by
      intro a ha
      rw [hz.1 a]
      have hc : (w669257 : ℤ) + 1 ≤ ⌈a⌉ := by
        rw [Int.add_one_le_iff, Int.lt_ceil]
        exact_mod_cast ha
      have hc' : (w669257 : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hc
      have := z.anti hc'
      rw [hz.2.2] at this
      exact le_bot_iff.1 this
    have := w560912.w323513 h1 h2
    rw [← w560912.w362420 f z] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have w138681 := w332073.w872407 t (w669257 : ℝ)
  have w144644 := w332073.w193805 t (w669257 : ℝ) (2 * (w669257 : ℝ)) (by positivity)
  have w441784 : dist (t • f) z ^ 2 = ∫ p, ((t : ℝ) * p.1 - p.2) ^ 2 ∂(w560912.w663959 f z) := by
    have e := w560912.w616879 (w560912.v563462 t f) (w560912.v563462 1 z)
    rw [w560912.w895427, integral_map (by fun_prop) (by fun_prop)] at e
    rw [w560912.v050755]
    conv_lhs => rw [← w560912.w955736 z]
    simp only [NNReal.coe_one, one_mul] at e
    exact e
  have hint : Integrable (fun p : ℝ × ℝ => ((t : ℝ) * p.1 - p.2) ^ 2) (w560912.w663959 f z) := by
    have h := (((w560912.w317781 f z).integrable_sq.const_mul ((t : ℝ) ^ 2)).sub
      ((w560912.w074202 f z).const_mul (2 * (t : ℝ)))).add (w560912.w039952 f z).integrable_sq
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : ∀ q : ℕ, dist (w560912.comp _ w138681 (c.w324956 g hg q)) (w560912.comp _ w144644 (c.w324956 g hg q)) ≤
      √(q : ℝ) * dist (t • f) z := by
    intro q
    have hd := w560912.w927665.w559687 _ _ w138681 w144644 (c.w324956 g hg q)
    rw [w358185 c hg hp q, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast] at hd
    have hI : ∫ a, ((t : ℝ) * a + w669257 - min (max ((t : ℝ) * a + w669257) 0) (2 * (w669257 : ℝ))) ^ 2 ∂f.v008408 ≤
        dist (t • f) z ^ 2 := by
      rw [w441784, ← w560912.w687610 f z, integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hint (hzr.mono fun p hp2 => ?_)
      have h := w332073.w253040 (u := (t : ℝ) * p.1 + w669257) (v := p.2 + w669257) (L := 2 * (w669257 : ℝ))
        (by linarith [hp2.1]) (by linarith [hp2.2])
      refine le_of_le_of_eq h ?_
      ring
    have hsq : dist (w560912.comp _ w138681 (c.w324956 g hg q)) (w560912.comp _ w144644 (c.w324956 g hg q)) ^ 2 ≤
        (√(q : ℝ) * dist (t • f) z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), hd]
      exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg q)
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ √(q : ℝ) * dist (t • f) z)]
    exact Real.sqrt_le_sqrt hsq
  have w764905 : ∀ q : ℕ, dist (w560912.comp _ w144644 (c.w324956 g hg q)) (w242690 c g hg hκ b w669257 θ q) ≤ b * √(q : ℝ) := by
    intro q
    unfold w242690
    have hd := w560912.w927665.w559687 _ _ w144644 (w596653 hκ b w669257 θ) (c.w324956 g hg q)
    have w362322 := w560912.w927665.w037161 (μ := (c.w324956 g hg q).v008408)
      (f := fun a => min (max ((t : ℝ) * a + w669257) 0) (2 * (w669257 : ℝ)) - w803127 κ b w669257 θ a) w743982.le hd
      (ae_of_all _ fun a => ?_)
    · rw [w560912.w501527, w322504.w414012, Fintype.card_fin, hM, mul_one] at w362322
      exact w362322
    · have w986238 : (t : ℝ) * a + w669257 = a / κ + w669257 := by rw [w592256]; ring
      simp only [w803127]
      rw [w986238]
      exact w332073.w055924 hb hθ w511358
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
    have hsq := w332073.w284132 (w459726 a' q) (w459726 (0 : M.F) q) (t • c.w324956 g hg q)
    rw [w070130 a' 0 q, w903466.w889675, w903466.w659468, w903466.w659468, mul_pow,
      w569116.w303705 hg c q] at hsq
    have w674725 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.w545985 c) -
        2 * ((t : ℝ) * w530770 (w459726 a' q) (c.w324956 g hg q) - t * w530770 (w459726 (0 : M.F) q) (c.w324956 g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul w190203.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [w674725]; exact hsq)
  have d3 : dist (w459726 (0 : M.F) q ⊞₂ (t • c.w324956 g hg q).v933416 (w669257 : ℝ))
      (w459726 (0 : M.F) q ⊞₂ w560912.comp _ w144644 (c.w324956 g hg q)) ≤ √(q : ℝ) * dist (t • f) z := by
    calc _ ≤ dist (w459726 (0 : M.F) q) (w459726 (0 : M.F) q) +
          dist ((t • c.w324956 g hg q).v933416 (w669257 : ℝ)) (w560912.comp _ w144644 (c.w324956 g hg q)) := w903466.w933315 _ _ _ _
      _ ≤ √(q : ℝ) * dist (t • f) z := by
        rw [dist_self, zero_add, ← w332073.w966874]
        exact key q
  have w485701 : dist (w459726 (0 : M.F) q ⊞₂ w560912.comp _ w144644 (c.w324956 g hg q)) (w043825 c g hg hκ b w669257 θ q) ≤
      b * √(q : ℝ) := by
    unfold w043825
    calc _ ≤ dist (w459726 (0 : M.F) q) (w459726 (0 : M.F) q) +
          dist (w560912.comp _ w144644 (c.w324956 g hg q)) (w242690 c g hg hκ b w669257 θ q) := w903466.w933315 _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact w764905 q
  have t1 := dist_triangle4 (w459726 (z.v933416 w669257) q) (w459726 (a'.v933416 w669257) q)
    (w459726 (0 : M.F) q ⊞₂ (t • c.w324956 g hg q).v933416 (w669257 : ℝ))
    (w459726 (0 : M.F) q ⊞₂ w560912.comp _ w144644 (c.w324956 g hg q))
  have t2 := dist_triangle (w459726 (z.v933416 w669257) q) (w459726 (0 : M.F) q ⊞₂ w560912.comp _ w144644 (c.w324956 g hg q))
    (w043825 c g hg hκ b w669257 θ q)
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h5 : √(q : ℝ) * dist (t • f) z ≤ √(q : ℝ) * (dist z a' + √T) := mul_le_mul_of_nonneg_left hzf hs0
  have e : √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + √(q : ℝ) * (dist z a' + √T) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T))
  rw [e]
  linarith

end w920300.w403676.w062624
