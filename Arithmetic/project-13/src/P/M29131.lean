import P.M74285
import P.M07507
import P.M48617
import P.M02152

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w040190

theorem w959864 {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ)
    (hμ : μ ∈ w247121 η' l) :
    l ≤ ρ * (v034202 η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (v579514 η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, v579514] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [v034202, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]

theorem w847700 {m n : ℕ} {x : w583508 W m} (hx : w762319 x) (hle : Le x (w851296 W)) {E : w131897 → ZMod (p ^ m)}
    (hE : w369767 E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : w225675 (x E) ≤ t := by
  refine (w823887 hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end w040190
open w040190

theorem w807624 : w040190 := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη w018422 hρ he hj
  have hp := hN.w023496
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((w247121 η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul w018422 hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ w247121 η' l <;> simp [w609296, hμ]
  obtain ⟨q, hq, w469651⟩ := w560844 (S := w247121 η' l) O w018422 hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((w247121 η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at w469651
  have w694965 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.w536605.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono w018422 hG (hq.smul w018422 hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.w512593
      have hi₀ : 0 ≤ v579514 η l := by rw [v579514]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, w452652, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ v579514 η l := by rw [v579514]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ w247121 η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact w959864 l.2 w694965 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.w649889 w018422 j.le_succ
  have hl := O.w099306 w018422 hG l
  have hy := O.w099306 w018422 hG (w999028 η l)
  refine ⟨q, ⟨⟨hG'.w228972, hG.w228972, hq.w228972⟩, ⟨by simpa using hG'.le, hG.w963061 w018422, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, w874199, -⟩ := w250976.1 hA
  have shift : w502244.w229237 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift w018422 hG le_rfl hL
  have w219413 : w502244.w229237 q (fun E => w999028 η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift w018422 hG le_rfl hL
  have label : ∀ v, w501155 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (w502244.v272779 p (w074350 v)) = l • L.G (j + 1) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.w372104 hA _
  have w042391 : w502244.v272779 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [w502244.v272779]
  have hu := w502244.w024930 label 6
  have ext := (w502244.w224038 (w502244.w595728 hp)).extend_apply c fun _ => 0
  have add : w512847 p (fun v => (w074350 v : ℤ))
      (fun v => (l • L.G (j + 1) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      w512847 p (fun v => (w074350 v : ℤ)) (fun v =>
          l • L.G (j + 1) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        w512847 p (fun v => (w074350 v : ℤ)) c 6 := by
    rw [w502244.w024930 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v),
        w502244.w024930 ext]
    refine (hx.w487303 w018422 hG hA _ hi _ (fun v w573381 => ?_) _).trans
        (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, w502244.v272779 p (w074350 i) = v := by simpa [w502244.v259673] using w573381
    exact (ext i).symm ▸ hc i
  set U := w512847 p (fun v => (w074350 v : ℤ))
    (fun v => l • L.G (j + 1) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have w657102 : v036057 W (w938979 η l) U = q (v642264 A₁ A₂ 6) ⊞₂ w999028 η l • (L.G j).up (j + 1) A₂ := by
    have w911673 : v036057 W (w938979 η l) (v812354 p (w070878 p) (w501155 (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        w501155 q (fun E => w999028 η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) :=
                w469651 A₁ A₂ hA
    rw [← w042391, ← w502244.w161903, ← hu, w219413.w372104 hA] at w911673
    exact w911673
  obtain ⟨w977210, -, iL⟩ := w250976.1 (w926828 hA 6)
  have w770535 : w521195 (v036057 W (w938979 η l) U) := w657102 ▸
    (w025576 iL (hq.w228972.w252960 _ w977210) (hq.w228972.eqv.v062926 w977210) (hy.w228972.eqv.v062926 w874199)).2 (hy.w228972.w252960 _ w874199)
  have w535036 : w521195 U := by
    have := (hx.w617778 w018422 hG hA (w070878 p) (w352282.w296191 w018422).ge
        (w352282.w243658 w018422)).2 0
    rw [hu, w502244.w161903, w042391]
    simpa using this
  have w539497 : ∀ v : Fin 3, v050344 (v908891 A₁ A₂)
      (l • L.G (j + 1) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => w005887 ((hx.w228972.eqv.v062926 (w250976.1 (w926828 hA _)).1).mono
      (w373903 (w181844.w918754 _ _) (w181844.w240671 _ _) _))
      ((hl.w228972.eqv.v062926 w874199).mono (w181844.w240671 _ _))
  have box := w610286 hA hi (w118409 (w085346 hp) w539497 6) (w118409 (w085346 hp) hc 6) (w938979 η l) w535036 w770535
  dsimp only [w136360]
  rw [add, ← w657102]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (w603083 _))
  have lt : ∀ v : Fin 3, w225675 (l • L.G (j + 1) (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤
      2 * l * t := by
    intro v
    have a := w847700 hG'.w228972 (by simpa using hG'.le)
        (w250976.1 (w926828 hA (w074350 v))).1 hj ht hN.w536605.1
    have b := w847700 up.1 up.2.2.1 w874199 hj ht hN.w536605.1
    refine (w342624 _ _).trans ?_
    rw [w889675, w889675]
    nlinarith [l.2]
  have w248409 : w225675 U ≤ 6 * l * t := by
    refine (w100240 p (w085346 hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (v908891 A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 :=
        (mul_le_mul_of_nonneg_right hj' lp).trans hN.w536605.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
  have hθ : (w938979 η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have w429991 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
