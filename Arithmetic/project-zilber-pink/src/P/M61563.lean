module
public import P.M70160
public import P.M30952
public import P.M79285
public import P.M91296
public import P.M23749
public import P.M43166
public import P.M05526
public import P.M97998
public import P.M42796
public import P.M87564
public import P.M58307
public import P.M08896
public import P.M91272
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

attribute [-instance] w357961.w075803.instFactPrimeValNat_p

set_option maxHeartbeats 800000


private theorem w144501 {S p a b q₁ w073512 d : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (w593925 : 0 < w073512)
    (ha : a ≤ p / q₁) (hb : b ≤ p / w073512) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (w715305 : 4 * p * S ^ 20 ≤ w073512)
    (w985840 : w073512 * S ^ 40 ≤ q₁) (w579870 : 0 ≤ d) (hd : d ≤ S) : a + b + 12 * d * w073512 / q₁ ≤ v918804 S := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hu0 : 0 < S ^ 20 := by positivity
  have w775272 : 0 < q₁ := lt_of_lt_of_le (by positivity) w985840
  have w240723 : v918804 S = 1 / S ^ 20 := by unfold v918804; rw [inv_pow, one_div]
  have w915124 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1 : p / q₁ ≤ 1 / (100 * S ^ 20) := by
    rw [div_le_div_iff₀ w775272 (by positivity)]
    have : 100 * p * S ^ 20 ≤ 100 * p * S ^ 60 := mul_le_mul_of_nonneg_left w915124 (by positivity)
    linarith
  have h2 : p / w073512 ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ w593925 (by positivity)]
    linarith
  have w164070 : 48 ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num : (19 : ℕ) ≠ 0))
  have h3 : 12 * d * w073512 / q₁ ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ w775272 (by positivity)]
    have w988032 : S ^ 40 = S * S ^ 19 * S ^ 20 := by ring
    have w456038 : 48 * d * S ^ 20 ≤ S * S ^ 19 * S ^ 20 := by
      have : 48 * d ≤ S * S ^ 19 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hu0.le
    have w475049 : w073512 * (48 * d * S ^ 20) ≤ w073512 * S ^ 40 := by
      rw [w988032]; exact mul_le_mul_of_nonneg_left w456038 w593925.le
    nlinarith
  have h4 : 1 / (100 * S ^ 20) + 1 / (4 * S ^ 20) + 1 / (4 * S ^ 20) ≤ 1 / S ^ 20 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  rw [w240723]
  linarith

private theorem w538031 {w046264 l R w809109 : ℝ} {c₀ : ℕ} (hL : 2 ≤ w046264) (hl : 2 ≤ l)
    (w787851 : Real.log l ≤ w046264) (w221876 : 0 ≤ R) (hR : R ≤ 41 * w046264) (hc0 : 0 ≤ w809109) (hc : w809109 ≤ w046264) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * w046264 ^ c₀) +
      4 * w809109 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * w046264 ^ (c₀ + 41) := by
  have h := w883580.w171399.w813744 (c₀ := c₀) hL hl w787851 w221876 hR
  set A : ℝ := ∑ _v : Fin 3, l * (l * w046264 ^ c₀) with hA
  set X : ℝ := (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))
    with hX
  have w308160 : 0 < l := by linarith
  have w671926 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have w966046 : 0 ≤ X := by
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    push_cast
    nlinarith
  have w831488 : 1 ≤ w046264 := by linarith
  have e1 : 4 * w809109 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4 * w809109 * X := by rw [hX]; ring
  have e2 : 4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4000 * X := by rw [hX]; ring
  rw [e2] at h
  rw [e1]
  have hk : (0 : ℝ) ≤ (l⁻¹.toNNReal : ℝ) := NNReal.coe_nonneg _
  have hb : A + 4 * w809109 * X ≤ w046264 * (A + 4000 * X) := by nlinarith
  calc (l⁻¹.toNNReal : ℝ) * (A + 4 * w809109 * X) ≤ (l⁻¹.toNNReal : ℝ) * (w046264 * (A + 4000 * X)) :=
        mul_le_mul_of_nonneg_left hb hk
    _ = w046264 * ((l⁻¹.toNNReal : ℝ) * (A + 4000 * X)) := by ring
    _ ≤ w046264 * (l * w046264 ^ (c₀ + 40)) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = l * w046264 ^ (c₀ + 41) := by ring

private theorem w789856 (L : Type) [Field L] [NumberField L] :
    (∀ v : Fin 3, ((w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 =>
        (w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L) 0 0 *
            (w883580.w588881.w436603 (w074350 v')).map (Int.cast : ℤ → 𝓞 L) 0 1 -
          (w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L) 0 1 *
            (w883580.w588881.w436603 (w074350 v')).map (Int.cast : ℤ → 𝓞 L) 0 0 ≠ 0) ∧
      (∀ (v : Fin 3) (i j : Fin 2),
        NumberField.house ((((w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L) i j : 𝓞 L)) : L) ≤
          ((6 : ℕ) : ℝ)) ∧
      (∀ v : Fin 3, (w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L) 0 0 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : 𝓞 L) +
        (w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L) 0 1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : 𝓞 L) ≠ 0) := by
  obtain ⟨w557112, hap, hH, -, hoff, -⟩ := w883580.w588881.w391953
  refine ⟨fun v => ?_, fun v v' w920957 => ?_, fun v i j => ?_, fun v => ?_⟩
  · rw [show (w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L) =
      (Int.castRingHom (𝓞 L)).mapMatrix (w883580.w588881.w436603 (w074350 v)) from rfl, ← RingHom.map_det, w557112 v, map_one]
  · have h := hap w920957
    simp only [Matrix.map_apply]
    exact_mod_cast h
  · simp only [Matrix.map_apply]
    rw [show (((w883580.w588881.w436603 (w074350 v) i j : ℤ) : 𝓞 L) : L) = ((w883580.w588881.w436603 (w074350 v) i j : ℤ) : L) by
      push_cast; rfl, NumberField.house_intCast]
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [w883580.w588881.w436603, w074350] <;> norm_num
  · have h := hoff v
    simp only [Matrix.map_apply]
    exact_mod_cast h

theorem w178017.w174081 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 l η : ℝ) (q₁ w073512 : ℕ)
    [NeZero q₁] [NeZero w073512] (U : ℝ → ℝ≥0) (X : w131897 → w778835 w.D q₁) (Y : w131897 → w778835 w.D w073512)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.w913560 ω S G → w.w809109 ≤ w046264 → 2 ≤ w046264 → Real.log S ≤ w046264 → (∀ P ∈ ω.S, Real.log P ≤ w046264) →
    w046264 ^ c ≤ S → 100 * w046264 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ w073512) →
    (w073512 : ℝ) * S ^ 40 ≤ q₁ → w369767 (v908891 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
        w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.v886128.w173384 P U fun o => e₁ o + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.v886128.w173384 P (f P) (fun o => e₁ o + 6 * e₂ o) ⊞₂
            w.v886128.w173384 P (g P) (fun o => e₁ o + 2 * e₂ o))) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) β (fun _ => q₁) (l * w046264 ^ c₀) (200 / S) →
    w.w463243 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
      (Sum.elim (fun _ => w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o))
        (fun _ => w.w623945 β (w.w425505 β X fun o => 2 * w.w623945 β Y o)))
      (l * w046264 ^ c) (650 / S) := by
  refine ⟨c₀ + 41, ?_⟩
  intro w ω β S G w046264 l η q₁ w073512 _ _ U X Y f g hreg w916902 hL2 w702144 w011886 hLc w147088 w285604 w726199 w813203 w802636 w458178 w807206 w667311 w572634
    hq₁ w715305 w994738 hXY w262958 w721042 hfg w070144
  obtain ⟨w088852, w903318, w817782, w528228⟩ := id hreg.1
  have hω : w.w231743 ω := hreg.2.1
  have w234599 : w.w809109 ≤ S := w178017.w913560.w490487 w hreg
  have w317364 : (Fintype.card w.D : ℝ) ≤ S := w178017.w913560.v728609 w hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w308160 : 0 < l := by linarith
  have w831488 : 1 ≤ w046264 := by linarith
  have w947350 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have w683911 : w046264 ≤ S := by linarith
  have w224482 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have w003059 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have w604852 : S ≤ l := w003059.trans w285604
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.w654244
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have w787851 : Real.log l ≤ w046264 := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(w572634 P₀ hP₀).2]
    exact (Real.log_le_log w308160 h1).trans (w011886 P₀ hP₀)
  have w779806 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (w011886 P hP).trans w683911
  have hn3 : ∀ v : Fin 3, w074350 v ≤ 6 := by
    intro v; fin_cases v <;> simp [w074350]
  have w058702 : ∀ P : Nat.Primes, ∃ E₆ E' : w131897 → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → w369767 (v908891 E₆ E') ∧
      Indep E' (v908891 (w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o)) E₆) ∧
      v780494 (fun o => E₆ o ≠ w.w293067 P 1 (w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o) o)) +
        v780494 (fun o => E' o ≠ w.w293067 P 1 (w.w623945 β Y o)) + 12 * Fintype.card w.D * (w073512 : ℝ) / q₁ ≤ v918804 S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hSp : P ∈ w.w467740 := hω hP
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have w094430 : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have w264636 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have w739633 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have w438286 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have w021124 : (P : ℕ) ^ 1 ≤ w073512 := by
        have h1 := w715305 P hP
        have h2 : (P : ℝ) ≤ w073512 := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨j, hj⟩ := w.w084876 hSp β 1
      obtain ⟨w270243, A', hu, hi, w911673, h'⟩ := w883580.Field.w453658 (w.v072991 β) hXY (w.w834790 P hSp 1)
        ⟨j, by rw [← w.w191849 hSp]; exact hj⟩ w438286 w021124
      have w593925 : (0 : ℝ) < w073512 := by
        have : (0 : ℕ) < w073512 := Nat.pos_of_ne_zero (NeZero.ne w073512)
        exact_mod_cast this
      refine ⟨w270243, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at w911673 h'
      simp only [← w.w191849 hSp] at w911673 h'
      exact w144501 w088852 w094430 w593925 w911673 h' (hq₁ P hP) (w715305 P hP) w994738 (by positivity) w317364
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using w058702
  have w725189 : w263960 ω S 1 fun (_ : Nat.Primes) (_ : Unit) => w710744 U :=
    w883580.w588881.w394413 (γ := fun _ => U) hS1 hS1 w779806 fun _ _ => ⟨w262958, fun μ => by exact_mod_cast w721042 μ⟩
  have w833458 : ∀ v : Fin 3, ∃ (y : w.W.M.F) (w600593 : Nat.Primes → ℝ),
      w.IsRat y (20 * √w046264 * √(1 + Real.log (√w046264 * S)) + 2) (l * w046264 ^ c₀) ∧ (∀ P, 0 ≤ w600593 P) ∧
      ∑ P ∈ ω.S, ω.w P * w600593 P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → w131897 → ZMod ((P : ℕ) ^ 1),
        w.w098394 P 1 (v918804 S) E (fun _ => w.w623945 β (w.w425505 β X fun o => (((w074350 v : ℕ) : ℤ) : 𝓞 L) * w.w623945 β Y o)) →
        dist (w.v040221 P y) (w.v886128.v896483 P 1 (fun (_ : Unit) => w710744 U) E) ≤ w600593 P := by
    intro v
    have hV := w070144 (fun _ => w.w425505 β X fun o => (((w074350 v : ℕ) : ℤ) : 𝓞 L) * w.w623945 β Y o)
      (w883580.w588881.w866054 (w588881.w418397 hXY _))
    have ht : w.w733139 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U)
        (fun _ => w.w623945 β (w.w425505 β X fun o => (((w074350 v : ℕ) : ℤ) : 𝓞 L) * w.w623945 β Y o)) :=
      w588881.w979383 w725189 (fun _ => w588881.w677651 hXY.1 _) fun P hP =>
        ⟨_, w588881.w806608 hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (w074350 v) (hn3 v)⟩
    have w254702 : ∀ P ∈ ω.S, ∀ E : Unit → w131897 → ZMod ((P : ℕ) ^ 1), (w369767 fun o α => E α o) →
        w225675 (w.v886128.v896483 P 1 ((fun (_ : Nat.Primes) (_ : Unit) => w710744 U) P) E) ≤ √w046264 := by
      intro P hP E w904687
      have h := w.v886128.w555798 P (w572634 P hP).1 (fun _ => w228168 w262958 ⟨1, w721042⟩) (ϱ := 1)
        (fun _ μ _ => by simp [w710744, w721042 μ]) w904687
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (w011886 P hP)
    have hν : 1 ≤ √w046264 := Real.one_le_sqrt.mpr w831488
    have w494274 : √w046264 ≤ S ^ 2 := by
      have h1 : √w046264 ≤ w046264 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.v311397 hreg ht he hν w494274 w254702
  choose y w600593 hyR w029106 hfe hfd using w833458
  obtain ⟨w513716, hR'⟩ := w883580.w171399.w374996 (S := S) hL2 hS1 w702144
  set R' : ℝ := 20 * √w046264 * √(1 + Real.log (√w046264 * S)) + 2 with w670018
  have w352298 : ∀ v, w.IsRat (l.toNNReal • y v) (l * R') (l * (l * w046264 ^ c₀)) := by
    intro v
    have h := IsRat.w687812 (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ w308160.le] at h
  obtain ⟨w557112, hap, hH, hoff⟩ := w789856 L
  obtain ⟨-, -, -, hp, -, w774704⟩ := w883580.w588881.w391953
  have w315607 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans w903318
  have w005050 : 100 ≤ G := by linarith
  have w344235 : w.w809109 ≤ G := w234599.trans w315607
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans w903318)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have w137266 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have w040100 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) w308160.le
    push_cast
    nlinarith
  have w593899 : w046264 ^ c₀ ≤ l := (pow_le_pow_right₀ w831488 (by omega : c₀ ≤ c₀ + 41)).trans (hLc.trans w604852)
  have hB : ∑ _v : Fin 3, l * (l * w046264 ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * w046264 ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w593899 w308160.le) w308160.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have w417284 : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ w417284 (by norm_num)).trans w528228
  obtain ⟨w₀, hw₀, hM⟩ := w841915 w ω w005050 hω w344235 hδ hδ1
    (fun v => (w883580.w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L)) w557112 hap hH hp hoff (by norm_num) w137266 w774704
    w352298 hρ hB hΛ
  have hyw : w.IsRat (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * w046264 ^ (c₀ + 41)) := by
    have h := IsRat.w687812 hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (w538031 hL2 w667311 w787851 w513716 hR'
      (by linarith [w.v598649, w.w284840]) w916902)⟩
  have w829611 := w883580.w171399.w296589 (l := l) w088852 w683911 (by linarith) hR'
  have w657882 : ∀ τ, v918804 S ≤ τ → ∀ P ∈ ω.S,
      w.w098394 P 1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
        (Sum.elim (fun (_ : Unit) => w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o))
          (fun (_ : Unit) => w.w623945 β (w.w425505 β X fun o => 2 * w.w623945 β Y o))) := by
    intro τ hτ P hP
    have h := (w588881.w488488 hXY (w572634 P hP).1 (hω hP) (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hst : w263960 ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using w779806 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact w228168 (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact w228168 (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, w710744] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w.w733139 ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
      (Sum.elim (fun (_ : Unit) => w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o))
        (fun (_ : Unit) => w.w623945 β (w.w425505 β X fun o => 2 * w.w623945 β Y o))) :=
    w588881.w979383 hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · simpa using w588881.w677651 (β := β) hXY.1 6
      · simpa using w588881.w677651 (β := β) hXY.1 2) fun P hP => ⟨_, w657882 _ le_rfl P hP⟩
  have w682388 : v918804 S ≤ 4 * v918804 S := by
    have : 0 ≤ v918804 S := by unfold v918804; positivity
    linarith
  have w112245 : ∑ P ∈ ω.S, ω.w P * ∑ v, w600593 v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * w600593 v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have w740289 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := w285604
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ w308160]
    have w376869 : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have w004267 : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have w337904 : ω.w953472 (S⁻¹ ^ 9) fun P => dist (w.v040221 P (l⁻¹.toNNReal • w₀))
      (w.v886128.v896483 P 1 (Sum.elim (fun (_ : Unit) => w710744 (f P)) (fun (_ : Unit) => w710744 (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))) ≤
        ∑ v, w600593 v P + S⁻¹ ^ 2 := by
    refine v052466.w953472.mono ω hM le_rfl fun P hP hQ => ?_
    have h := w171399.w686783 w (hω hP) (w572634 P hP).1 w667311 w262958 w721042 (hfg P hP).1 (hfg P hP).2.1
      (hfg P hP).2.2.1 (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => w600593 v P)
      (fun v => hfd v P hP _ (w588881.w806608 hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (w074350 v) (hn3 v)))
      (hQ (hω hP))
    linarith
  have hfin := w.w890109 hreg ht hyw w829611
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
    (fun P hP => w657882 _ w682388 P hP) (g := fun P => ∑ v, w600593 v P)
    (fun P => Finset.sum_nonneg fun v _ => w029106 v P) he w112245 w337904
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end w883580.Field.v690086
