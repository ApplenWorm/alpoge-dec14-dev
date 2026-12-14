module
public import P.M54999
public import P.M77227
public import P.M84127

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace v887503
open w357961 w357961.w080701 w903466

def w506560 (w : w178017) (ω : v052466) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => e (μ / l)) (fun _ => q) B err

def w496956 (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem w496956.w734125 {l : ℝ} {e : ℝ → ℝ≥0} (h : w496956 l e) (k : ℕ) : w496956 l (w734125 k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨w625221 k hm, fun x => (w858781 k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (w858781 k e x)).trans (hx x hx0), fun x w713276 => hs x ?_⟩
  intro h0
  apply w713276
  exact le_antisymm ((w858781 k e x).trans h0.le) (by positivity)

theorem w496956.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : w496956 l e) (k n : ℕ) :
    w496956 l ((w883580.w734125 k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.w734125 k)

theorem w075838 : ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    w913560 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → w496956 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w506560 w ω S l e q₀ B err →
    w506560 w ω S l (w734125 k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (w734125 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := w239302
  refine ⟨c, fun w ω S G L l B err k b q q₀ _ _ e hreg hL hLc hS hP hl w726199 he w464893 w809222 w394241 hb hbL hbq hq hB
    w032394 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1]
  have w308160 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, w162504⟩ := he
  have w990265 : (fun μ => w659810 l e μ / l.toNNReal) = fun μ => e (μ / l) := funext (w534169 w308160 e)
  have w387987 : (fun μ => w734125 k (w659810 l e) μ / l.toNNReal) = fun μ => w734125 k e (μ / l) := by
    rw [w350335 w308160]; exact funext (w534169 w308160 _)
  have hmeas : Measurable (w659810 l e) := by
    unfold w659810
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have w700477 : ∀ μ, (w659810 l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [w659810, NNReal.coe_mul, Real.coe_toNNReal l w308160.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have w952903 : ∀ μ, 0 ≤ μ → (w659810 l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ w308160.le)
    simp only [w659810, NNReal.coe_mul, Real.coe_toNNReal l w308160.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this w308160.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, w659810 l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have w713276 : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [w659810, h0])
    obtain ⟨h1, h2⟩ := w162504 _ w713276
    constructor
    · exact (div_le_div_iff_of_pos_right w308160).mp h1
    · have := (div_le_iff₀ w308160).mp h2; linarith
  have w660186 : w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w659810 l e μ / l.toNNReal)
      (fun _ => q₀) B err := by rw [w990265]; exact h
  have h1 := hc w ω S G L l B err k b q q₀ (w659810 l e) hreg hL hLc hS hP hl w726199 hmeas w700477 w952903 hsupp w464893 w809222 w394241
    hb hbL hbq hq hB w032394 hq₀ w660186
  rw [w387987] at h1
  unfold w506560
  refine w463491 w h1 (le_of_eq ?_) le_rfl
  rw [w350335 w308160, w414790 w308160, w414790 w308160]
  field_simp

end v887503
end w883580
