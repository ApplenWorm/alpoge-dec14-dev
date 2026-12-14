module
public import P.M52649
public import P.M77931
public import P.M38055
public import P.M75330
public import P.M87557
public import P.M47195
public import P.M01794
public import P.M69371

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace w548397
open w883580.v088177

section w116301
variable {w : w178017} {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA w563421 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem w837991 {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (w591162 : ∀ μ, γ μ ≤ 1) : w849085 n (w710744 γ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => ?_⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold w710744
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold w710744
    split_ifs
    · exact w591162 μ
    · exact zero_le_one
  · simp [w710744]
  · unfold w710744
    split_ifs with h0
    · omega
    · rfl

theorem w148684 {ω : v052466} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w263960 ω S n (fun (_ : Nat.Primes) i => w710744 (f i)) := by
  refine ⟨fun P _ => ⟨fun i => w837991 hn (hf i) (hf1 i), fun i d μ => ?_⟩, hc, hP⟩
  have : w710744 (f i) d μ ≤ 1 := by
    unfold w710744
    split_ifs
    · exact hf1 i μ
    · exact zero_le_one
  exact le_trans (by exact_mod_cast this) hS

theorem w455611 (g : w566519) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (v117186 A α (w794037 g L m ℓ wd ν)).toNNReal := by
  have hc : Continuous (v117186 A α) := by
    unfold v117186
    fun_prop
  exact (hc.measurable.comp (w080415 g L m ℓ wd)).real_toNNReal

theorem w195650 (A α : ℕ) (x : ℝ) : (v117186 A α x).toNNReal ≤ 1 := by
  have : v117186 A α x ≤ 1 := min_le_left _ _
  exact Real.toNNReal_le_one.mpr this

theorem w652929 {γ : ℝ → ℝ≥0} (w591162 : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (w710744 γ d μ : ℝ) ≤ 1 := by
  have : w710744 γ d μ ≤ 1 := by
    unfold w710744
    split_ifs
    · exact w591162 μ
    · exact zero_le_one
  exact_mod_cast this

theorem w141735 {g : w566519} {L m : ℕ} {wd : ℝ} (w304552 : 2 ≤ (m : ℝ)) (hj : 0 < g.w274817 L)
    (w493926 : g.w274817 L ≤ (m : ℝ) * wd) :
    0 ≤ w893857 g L m ((m : ℝ) * wd) ∧
    g.w274817 L / 2 * Real.exp (((w893857 g L m ((m : ℝ) * wd) : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) := by
  have hm : 1 ≤ (m : ℝ) := by linarith
  have w348666 : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have w942395 : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (w304552.trans (le_self_pow₀ hm (by norm_num)))
  have hj2 : 0 < g.w274817 L / 2 := by positivity
  have hx1 : 1 ≤ (m : ℝ) * wd / (g.w274817 L / 2) := by
    rw [le_div_iff₀ hj2]
    linarith
  have w463900 : 0 ≤ Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) := Real.log_nonneg hx1
  have w107963 : w893857 g L m ((m : ℝ) * wd) =
      ⌊Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := rfl
  refine ⟨?_, ?_⟩
  · rw [w107963]
    exact Int.floor_nonneg.mpr (div_nonneg w463900 w348666.le)
  · have hfl : ((w893857 g L m ((m : ℝ) * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
        Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) := by
      rw [w107963]
      have := Int.floor_le (Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
      rwa [le_div_iff₀ w348666] at this
    have w751357 : (w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
      unfold w108474
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)
      have h2 : ((⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          ((1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ + 1) * ((m : ℝ) ^ 40)⁻¹ :=
        mul_le_mul_of_nonneg_right hc.le w348666.le
      rw [add_mul, div_mul_cancel₀ _ w348666.ne'] at h2
      linarith
    have hsum : (((w893857 g L m ((m : ℝ) * wd) : ℤ) : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
        ((m : ℝ) ^ 40)⁻¹ ≤ Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) + 1 := by
      rw [add_mul]
      linarith
    have hM : 0 ≤ (m : ℝ) * wd := by linarith
    calc g.w274817 L / 2 * Real.exp ((((w893857 g L m ((m : ℝ) * wd) : ℤ) : ℝ) +
          w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.w274817 L / 2 * Real.exp (Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) * wd * Real.exp 1 := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
          field_simp
      _ ≤ 3 * ((m : ℝ) * wd) := by
          have := Real.exp_one_lt_d9
          nlinarith

theorem w695935 {g : w566519} {L m h : ℕ} {ℓ wd : ℝ} {iA w563421 : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (w721472 : 0 < wd) (hj : 0 < g.w274817 L) (hE : w878463 g L m h ℓ wd iA w563421) :
    ∫ μ, w794037 g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hle : ∀ μ, w794037 g L m ℓ wd μ ≤ (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ := by
    intro μ
    by_cases h1 : μ ≤ g.w274817 L / 3
    · rw [hE.2.2.2.2 μ h1]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    by_cases h2 : 2 * ((m : ℝ) * wd) < μ
    · rw [w485285 hm hℓ w721472 h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    have w860464 : g.w274817 L / 3 < μ := lt_of_not_ge h1
    have h2' : μ ≤ 2 * ((m : ℝ) * wd) := le_of_not_gt h2
    rw [Set.indicator_of_mem (show μ ∈ Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd)) from ⟨by linarith, h2'⟩)]
    exact (w475529 hm hℓ μ).2
  have hint : Integrable ((Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ μ, w794037 g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (w475529 hm hℓ μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * ((m : ℝ) * wd) := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]

theorem w091274 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) (hE : w878463 g L m h ℓ wd iA w563421)
    (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : w755899 κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (w488986 : 10 ≤ κ₃) (w911296 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, w264242 κ₃ ω g L m h k Y ℓ S G wd → w755899 κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.w274817 L / 2 * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.v753664 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ =>
          (v117186 (2 ^ h) α (w725566 ((fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.w274817 L / 2) j₁ j₂ μ)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, w725566 ((fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.w274817 L / 2) j₁ j₂ μ) +
          g.w274817 L / 2 * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => w710744 fun ν =>
              (v117186 (2 ^ h) (2 ^ h - 1 - ((w105730 x).1 : ℕ)) (w794037 g L m ℓ wd ν)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hreg := w907243.w219248
  have w469271 := w907243.w451418
  have w829658 : (10 : ℝ) ^ 6 ≤ m := w907243.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have w946990 : (2 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have w304552 : 2 ≤ m := by exact_mod_cast w946990
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have w848464 : (1 : ℝ) ≤ ℓ := by linarith [w907243.w378657]
  have w321437 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have w364097 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ w321437 (by omega)) w907243.w182705
  have w898539 : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) w907243.w414919
  have w990224 : S ^ 10 ≤ wd := w930348 w907243
  have w807260 : 0 < wd := lt_of_lt_of_le (by positivity) w990224
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := w907243.w349825
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have w732227 : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have w462342 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have w301569 : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have w920477 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have w773064 : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := w907243.w278835 P hP
    have w308160 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have w210232 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans w210232) w308160 (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := w898539
  have hj : 0 < g.w274817 L := by
    unfold w566519.w274817 w566519.w400052
    exact mul_pos g.w751549 (Real.exp_pos _)
  have w493926 : g.w274817 L ≤ (m : ℝ) * wd := by
    calc g.w274817 L ≤ g.w274817 L * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := w907243.w622578
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left w807260.le hm1
  obtain ⟨hj₂, w354342⟩ := w141735 w946990 hj w493926
  have w515705 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have w142167 := w354342.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (w893857 g L m ((m : ℝ) * wd)) (w907243.mono w488986 w911296)
    (w323483 w907243 w911296 (w903494 w907243 hq)) le_rfl hj₂ w142167
  have hint := w695935 w304552 w848464 w807260 hj hE
  have w802455 : 0 ≤ ∫ μ, w794037 g L m ℓ wd μ :=
    integral_nonneg fun μ => (w475529 w304552 w848464 μ).1
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w881253 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have w462571 : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ w321437 w911296
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ w321437 (by omega)
  have w646646 : 0 ≤ (m : ℝ) * wd := by positivity
  have w076856 : 0 ≤ g.w274817 L / 2 * Real.exp (((w893857 g L m ((m : ℝ) * wd) : ℝ) +
      w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have w137697 : Real.log q * (∫ μ, w794037 g L m ℓ wd μ) +
      g.w274817 L / 2 * Real.exp (((w893857 g L m ((m : ℝ) * wd) : ℝ) +
        w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, w794037 g L m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint w802455 (by positivity)
    have h2 := mul_le_mul w354342 w462571 (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have w789047 := mul_le_mul_of_nonneg_left w137697 (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have w048192 : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) w898539)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) w990224)
  have w655779 : 1 ≤ wd := le_trans (one_le_pow₀ hm1) w048192
  have w022361 : (200 * ℓ) ^ κ ≤ m := w907243.w182705
  have w905260 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := w048192.trans (le_self_pow₀ w655779 (by norm_num))
    have w376869 : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul w732227 (mul_le_mul_of_nonneg_left w022361 (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := w907243.w014980
  have w247230 : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) w905260
  have hmeas : ∀ α : ℕ, Measurable fun ν => (v117186 (2 ^ h) α (w794037 g L m ℓ wd ν)).toNNReal :=
    fun α => w455611 g L m (2 ^ h) α ℓ wd
  have w399561 : ∀ (α : ℕ) μ, (v117186 (2 ^ h) α (w794037 g L m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => w195650 _ _ _
  have H2 : w.v753664 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    w178017.v753664.mono' H1 w789047 le_rfl
  have w508644 : w263960 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g L m ℓ wd ν)).toNNReal) :=
    w148684 le_rfl (fun α => hmeas α) (fun α => w399561 α) hS1 w301569 (w773064 1 (by omega))
  have w478572 : w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => w178017.w463243.v310850 (by omega) w508644 (H2 X hX)
  have w216564 : w263960 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g L m ℓ wd ν)).toNNReal) :=
    w148684 (by omega) (fun α => hmeas α) (fun α => w399561 α) hS1 w301569 (w773064 (2 * m) le_rfl)
  have w836303 : w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine w230065.w912861 Fin.revPerm (fun _ => rfl) w216564 (fun P _ α => ?_) w478572
    have hα := α.isLt
    have w501435 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [w501435]
  have w678560 := w178017.v753664.v227210 (w := w) hreg (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => w247230)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact w905260)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => w837991 (by omega) (hmeas _) (w399561 _))
    (fun _ P α d μ => w652929 (w399561 _) d μ)
    (w949667 w907243 hq (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => w836303)
  have w835137 : w263960 ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (w794037 g L m ℓ wd ν)).toNNReal) :=
    w148684 (by omega) (fun y => hmeas _) (fun y => w399561 _) hS1 w920477 (w773064 (2 * m) le_rfl)
  have w009958 := w230065.w912861 w105730.symm (q := fun _ => q) (fun _ => rfl) w835137
    (a' := fun (_ : Nat.Primes) (x : σ) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - ((w105730 x).1 : ℕ)) (w794037 g L m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) w678560
  refine w178017.v753664.mono' w009958 (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end w116301

end w548397
end w883580
