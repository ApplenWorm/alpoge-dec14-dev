module
public import P.M91773
import P.M68443

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w521115
open v556251 v517067

theorem w026986 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 :=
  fun _ _ _ => by dsimp only; split_ifs <;> linarith

theorem w468475 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have hV : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hV' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    (mono.comp fun _ _ h => sub_le_sub_right h φ).intervalIntegrable
  have h₁ := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((hV a c).sub hV') fun t _ => inc t
  rw [intervalIntegral.integral_sub (hV a c) hV', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
  have up := intervalIntegral.integral_mono_on (by linarith : c - φ ≤ c) (hV _ _) intervalIntegrable_const
    fun t _ => le t
  have low := intervalIntegral.integral_mono_on (by linarith : a - φ ≤ a) intervalIntegrable_const (hV _ _)
    fun _ ht => mono ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
  nlinarith

theorem w433409 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key : ∀ s, 0 ≤ s → ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := fun s hs => by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (w026986 hm).intervalIntegrable,
      intervalIntegral.integral_div, w266065 (by linarith) hs (w026986 hm)]
    have h := w468475 mono le hφ.le anti inc (by linarith : -s ≤ s)
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : v556251} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def w627208 (n : T.Sub ι) (t : ℝ) : ℝ := T.tow738040.w907786 (n ⊓ T.w857491 (-t) (T.o.pow ι))

private theorem w800428 (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.w857491 t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (w366062 t (T.w217317 ι))

private theorem w296715 (hn : n ∈ T.L ι) : Monotone (w627208 n) := fun _ _ h =>
  w775045 (w800428 hn _) (w800428 hn _) (inf_le_inf_left n (w884251 (neg_le_neg h) w909028))

private theorem w863056 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.w857491 (-t) S ≤ n) (hφ : 0 ≤ φ) : T.w282760 S φ ≤ w627208 n t - w627208 n (t - φ) := by
  have sub : T.w857491 (-(t - φ)) (T.o.pow ι) ≤ T.w857491 (-t) (T.o.pow ι) := w884251 (by linarith) w909028
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (w296715 hn (by linarith))) ?_
  rw [w627208, w627208, ← w623840 (w800428 hn _) (w800428 hn _) (inf_le_inf_left n sub)]
  calc T.rel S (T.w857491 φ (T.o.pow ι)) = T.rel (T.w857491 (-t) S) (T.w857491 (-(t - φ)) (T.o.pow ι)) := by
        rw [← w530617 (-t) hS (w388190 φ), w025931, show -t + φ = -(t - φ) by ring]
    _ ≤ T.rel (n ⊓ T.w857491 (-t) (T.o.pow ι)) (T.w857491 (-(t - φ)) (T.o.pow ι)) :=
        T.tow924590.w473026 (le_inf le ((w369498 (-t) hS w909028).2 ho)) _
    _ = _ := T.tow924590.v518576 (by rw [inf_eq_right.2 (inf_le_inf_left n sub), inf_assoc, inf_eq_right.2 sub])

private theorem w854791 (hn : n ∈ T.L ι) :
    Tendsto (fun t => w627208 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, w627208 n (-t) + t * Fintype.card ι = -(T.rel (T.w857491 t (T.o.pow ι)) n).toReal := fun t => by
    have hW := w366062 t (T.w217317 ι)
    have e' : T.rel (T.w857491 t (T.o.pow ι)) n = T.rel (T.w857491 t (T.o.pow ι)) (n ⊓ T.w857491 t (T.o.pow ι)) := by
      rw [← T.tow924590.w961613 _ n, inf_comm]
    rw [w627208, neg_neg, e', w623840 hW (w800428 hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (w775045 hW (w800428 hn t) inf_le_right)),
      w823448 t (T.w217317 ι), T.tow738040.w464316 ι]
    ring
  simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nhds_bot_mono' (T.tails n hn) fun _ => le_add_self)).neg

theorem w161612 (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.w857491 (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.w282760 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.w282760 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.tow738040.w907786 n :=
  w433409 (V := w627208 n) (w296715 hn)
    (fun _ => w775045 hn (w800428 hn _) inf_le_left) hφ (Nat.cast_nonneg _) (w854791 hn)
    (fun _ _ h => w332222 (ho _) (anti h) hφ.le) (fun t => w863056 hn (hA t) (ho t) (le t) hφ.le) int

end w357961.w521115
