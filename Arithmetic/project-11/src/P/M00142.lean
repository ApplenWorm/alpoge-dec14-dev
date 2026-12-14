module

public import P.M91773
import P.M68443

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w521115
open v556251 v517067

theorem w026986 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem w468475 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have w318804 : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub w318804) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) w318804, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have w057773 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top w057773
  linarith

theorem w433409 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := w468475 mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (w026986 hm).intervalIntegrable,
    w266065 hc' hc (w026986 hm), intervalIntegral.integral_div]
  linarith

variable {T : v556251} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def w627208 (n : T.Sub ι) (t : ℝ) : ℝ := T.tow738040.w907786 (n ⊓ T.w857491 (-t) (T.o.pow ι))

private theorem w800428 (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.w857491 t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (w366062 t (T.w217317 ι))

private theorem w296715 (hn : n ∈ T.L ι) : Monotone (w627208 n) := fun _ _ h =>
  w775045 (w800428 hn _) (w800428 hn _) (inf_le_inf_left n (w884251 (neg_le_neg h) w909028))

private theorem w863056 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.w857491 (-t) S ≤ n) (hφ : 0 ≤ φ) : T.w282760 S φ ≤ w627208 n t - w627208 n (t - φ) := by
  have low : T.w857491 (-(t - φ)) (T.o.pow ι) ≤ T.w857491 (-t) (T.o.pow ι) := w884251 (by linarith) w909028
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (w296715 hn (sub_le_self t hφ))) ?_
  rw [w627208, w627208, ← w623840 (w800428 hn _) (w800428 hn _) (inf_le_inf_left n low),
    ← w530617 (-t) hS (w388190 φ), w025931, show -t + φ = -(t - φ) by ring]
  refine (T.w473026 (le_inf le ((w369498 _ hS w909028).2 ho)) _).trans_eq (T.v518576 ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem w854791 (hn : n ∈ T.L ι) :
    Tendsto (fun t => w627208 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := w366062 t (T.w217317 ι)
    rw [Function.comp_apply, ← T.w961613, inf_comm, w623840 ht (w800428 hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (w775045 ht (w800428 hn t) inf_le_right)), w823448 t (T.w217317 ι),
      w738040.w464316, w627208, neg_neg]
    ring

theorem w161612 (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.w857491 (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.w282760 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.w282760 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.tow738040.w907786 n :=
  w433409 (w296715 hn) (fun _ => w775045 hn (w800428 hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (w854791 hn) (fun x _ h => w332222 (ho x) (anti h) hφ.le)
    (fun b => w863056 hn (hA b) (ho b) (le b) hφ.le) int

end w357961.w521115
