module
public import P.M60270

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

def w704323 (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem w547482 {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ w704323 l e :=
  mul_nonneg hl (integral_nonneg fun x => (e x).2)

theorem w206211 {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : w496956 l e) : w704323 l e ≤ 2 * l := by
  obtain ⟨hm, h1, -, hs⟩ := he
  have hle : ∫ x, (e x : ℝ) ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (e x).2)
      ((continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : e x = 0
    · simp only [hx, NNReal.coe_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · obtain ⟨h1x, w951793⟩ := hs x hx
      have hx0 : 0 ≤ x := le_trans (by positivity) h1x
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨hx0, w951793⟩)]
      exact_mod_cast h1 x
  have hint : ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x = 2 := by
    rw [integral_indicator measurableSet_Icc]
    simp
  unfold w704323
  nlinarith [hle, hint]

def w439721 (c : ℕ) : Prop :=
  ∀ (w : w178017) (ω : v052466) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q] [NeZero q₀] (e : ℝ → ℝ≥0),
    w913560 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → w496956 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w506560 w ω S l e q₀ B err →
    w506560 w ω S l (w734125 k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (w734125 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S)

def w792711 (w : w178017) (ω : v052466) (S G l : ℝ) : Prop :=
  ∀ (e : ℝ → ℝ≥0) (q q' : ℕ) [NeZero q] [NeZero q'] (B err : ℝ), w496956 l e →
    w323743 ω S 1 (fun _ : Unit => q) → w323743 ω S 1 (fun _ : Unit => q') → (q' : ℝ) * S ^ 20 ≤ q → B ≤ G → err ≤ 1 →
    w506560 w ω S l e q B err → w506560 w ω S l e q' (B + 2 * S ^ 45) (err + 2 / S)

structure w192698 (w : w178017) (ω : v052466) (S G L l : ℝ) (b w930378 K : ℕ) : Prop where
  reg : w913560 ω S G
  w513889 : 3 ≤ K
  w205866 : (K : ℝ) ≤ L ^ 2
  w388409 : 100 ≤ L
  w164282 : Real.log S ≤ L
  w238782 : ∀ P ∈ ω.S, Real.log P ≤ L
  w807023 : L ^ w930378 ≤ S
  w458235 : S ^ 60 ≤ l
  w570789 : l ^ 2 ≤ G
  w794754 : ∀ P ∈ ω.S, l ^ 2 ≤ P
  w399915 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b
  bL : Real.log b ≤ 30 * L
  step : w439721 w930378
  shrink : w792711 w ω S G l

namespace w192698
variable {w : w178017} {ω : v052466} {S G L l : ℝ} {b w930378 K : ℕ} (hs : w192698 w ω S G L l b w930378 K)
include hs

theorem w304326 : 100 ≤ S := hs.reg.1

theorem w257669 : 0 < l := lt_of_lt_of_le (by have := hs.w304326; positivity) hs.w458235

theorem w747386 {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {B err : ℝ} (he : w496956 l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : B ≤ l * S) (w032394 : err ≤ S ^ (-(1 / 2) : ℝ))
    (hq₀ : q₀ = Nat.sqrt q * b) (h : w506560 w ω S l e q₀ B err) :
    w506560 w ω S l (w734125 K e) q
      (B + Real.log (Nat.sqrt q) * (2 * w704323 l (w734125 K e) - w704323 l e) + l * L ^ w930378)
      (err + 10 / S) :=
  hs.step w ω S G L l B err K b q q₀ e hs.reg (by linarith [hs.w388409]) hs.w807023 hs.w164282 hs.w238782 hs.w458235
    hs.w570789 he hs.w794754 hs.w513889 hs.w205866 hs.w399915 hs.bL hbq hq hB w032394 hq₀ h

end w192698

def v601406 (w : w178017) (ω : v052466) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (X E : ℝ) : Prop :=
  ∃ B err, w506560 w ω S l e q B err ∧ B ≤ w704323 l e * Real.log q + X ∧ err ≤ E

namespace w192698
variable {w : w178017} {ω : v052466} {S G L l : ℝ} {b w930378 K : ℕ} (hs : w192698 w ω S G L l b w930378 K)
include hs

theorem w687438 {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {X E : ℝ} (he : w496956 l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : w704323 l e * Real.log q₀ + X ≤ l * S)
    (hE : E ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b) (h : v601406 w ω S l e q₀ X E) :
    v601406 w ω S l (w734125 K e) q (X + w704323 l e * Real.log b + l * L ^ w930378) (E + 10 / S) := by
  obtain ⟨B, err, hH, w896707, w032394⟩ := h
  refine ⟨_, _, hs.w747386 he hbq hq (w896707.trans hB) (w032394.trans hE) hq₀ hH, ?_, by linarith⟩
  have w055743 : b ≠ 0 := by
    rintro rfl
    exact NeZero.ne q₀ (by simpa using hq₀)
  have w307765 : Nat.sqrt q ≠ 0 := by
    intro h0
    exact NeZero.ne q₀ (by simp [hq₀, h0])
  have w463900 : Real.log q₀ = Real.log (Nat.sqrt q) + Real.log b := by
    rw [hq₀]; push_cast
    exact Real.log_mul (by exact_mod_cast w307765) (by exact_mod_cast w055743)
  have key := w042867 (B := B) (d := w704323 l e) (d' := w704323 l (w734125 K e))
    (w234265 := Real.log (Nat.sqrt q)) (w340156 := Real.log b) (w491114 := Real.log q) (ex := X)
    (by rw [← w463900]; exact w896707) (w415341 q) (w547482 hs.w257669.le _)
  linarith

theorem w239206 {e : ℝ → ℝ≥0} {q q' : ℕ} [NeZero q] [NeZero q'] {X E : ℝ} (he : w496956 l e)
    (hq : w323743 ω S 1 (fun _ : Unit => q)) (hq' : w323743 ω S 1 (fun _ : Unit => q')) (w985840 : (q' : ℝ) * S ^ 20 ≤ q)
    (hG : w704323 l e * Real.log q + X ≤ G) (hE : E ≤ 1) (h : v601406 w ω S l e q X E) :
    v601406 w ω S l e q' (X + w704323 l e * (Real.log q - Real.log q') + 2 * S ^ 45) (E + 2 / S) := by
  obtain ⟨B, err, hH, w896707, w032394⟩ := h
  refine ⟨_, _, hs.shrink e q q' B err he hq hq' w985840 (w896707.trans hG) (w032394.trans hE) hH, ?_, by linarith⟩
  have : w704323 l e * Real.log q' + (X + w704323 l e * (Real.log q - Real.log q') + 2 * S ^ 45) =
      w704323 l e * Real.log q + X + 2 * S ^ 45 := by ring
  linarith

end w192698

namespace w192698
variable {w : w178017} {ω : v052466} {S G L l : ℝ} {b w930378 K : ℕ} (hs : w192698 w ω S G L l b w930378 K)
include hs

theorem w572039 : 1 ≤ S := by linarith [hs.w304326]

theorem w855332 : S ≤ l :=
  le_trans (le_self_pow₀ hs.w572039 (by norm_num)) hs.w458235

theorem w089209 : S ^ 45 ≤ l :=
  le_trans (pow_le_pow_right₀ hs.w572039 (by norm_num)) hs.w458235

theorem w302504 : l * S ≤ G := by
  have := hs.w855332
  have := hs.w257669
  nlinarith [hs.w570789]

theorem v221347 : ω.S.Nonempty := by
  rcases Finset.eq_empty_or_nonempty ω.S with h | h
  · have := ω.w654244; rw [h] at this; simp at this
  · exact h

theorem w612931 : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := hs.v221347
  have h1 := hs.w399915 P hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast P.2.two_le
  have : (0 : ℝ) ≤ S ^ 21 := by have := hs.w572039; positivity
  nlinarith

theorem w773154 : 1 ≤ b := by
  have h := hs.w612931
  have : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ hs.w572039
  exact_mod_cast this.trans h

theorem w876729 : 1 ≤ Real.log b := by
  have h := hs.w612931
  have h3 : (3 : ℝ) ≤ S ^ 21 := le_trans (by linarith [hs.w304326]) (le_self_pow₀ hs.w572039 (by norm_num))
  have w924906 : (3 : ℝ) ≤ b := h3.trans h
  have : Real.exp 1 ≤ b := le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) w924906
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) this

theorem w506614 {n : ℕ} (hn : b ≤ n) (hln : Real.log n ≤ S) : w323743 ω S 1 (fun _ : Unit => n) := by
  intro _
  refine ⟨hln, fun P hP => ?_⟩
  have h1 := hs.w399915 P hP
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hS : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hs.w572039 (by norm_num)
  have w872332 : (b : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ S ^ 20 := by have := hs.w572039; positivity
  nlinarith

def U (_hs : w192698 w ω S G L l b w930378 K) : ℝ := l * (360 * L + 2 + L ^ w930378)

theorem w646969 {e : ℝ → ℝ≥0} (he : w496956 l e) :
    w704323 l e * Real.log b + l * L ^ w930378 ≤ hs.U := by
  have hm := w206211 hs.w257669 he
  have hm0 := w547482 hs.w257669.le e
  have hlb := hs.bL
  have w395729 : 0 ≤ Real.log b := le_trans zero_le_one hs.w876729
  have hl := hs.w257669
  have hL := hs.w388409
  unfold U
  nlinarith [mul_le_mul hm hlb w395729 (by linarith)]

theorem w393081 {e : ℝ → ℝ≥0} (he : w496956 l e) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 6 * Real.log b) :
    w704323 l e * x + 2 * S ^ 45 ≤ hs.U := by
  have hm := w206211 hs.w257669 he
  have hm0 := w547482 hs.w257669.le e
  have hlb := hs.bL
  have hl := hs.w257669
  have hL := hs.w388409
  have w238474 := hs.w089209
  have hLc : 0 ≤ L ^ w930378 := by positivity
  unfold U
  nlinarith [mul_le_mul hm hx hx0 (by linarith)]

end w192698

end v887503
end w883580
